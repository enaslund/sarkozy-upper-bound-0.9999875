"""Regenerate the two partitions, validate their witnesses, and sum the 19 graded and five coarse coefficient tables."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace

from check_tree import Checker

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
CLASS_COUNTS = {"LL20": 109200, "LL22": 92484}
SHARDS = 32
HIGH_DATA = HERE.parent / "high_roots" / "data"
HIGH_FLOORS = (52, 54, 56, 58, 60)


def check_initial_classes(work, workers):
    """Check intersections and Boolean mass independently of the class construction."""
    exe = work / "check_cylinders"
    subprocess.run(["g++", "-O3", "-std=c++17", "-fopenmp", HERE / "check_cylinders.cpp", "-o", exe], check=True)
    for name, count in CLASS_COUNTS.items():
        args = SimpleNamespace(graph=DATA / f"{name}_refine_graph.txt", order_file=DATA / f"{name}_refine_order.txt",
                               dmax=20, save_vals=None, class_costs=None, factors=None, exhaustive=False,
                               class_order="index")
        checker = Checker(args)
        edges = [(i, j) for j in range(checker.n) for i in range(checker.n) if checker.sig[i][j]]
        order = list(map(int, args.order_file.read_text().split()))
        assert sorted(order) == list(range(len(edges)))
        rank = [0] * len(edges)
        for i, edge in enumerate(order):
            rank[edge] = i
        checker.setup(edges, rank)
        m = len(edges)
        assert len(checker.classes) == count
        total = 0
        words = (m + 63) // 64
        cubes = work / f"{name}_cylinders.txt"
        with cubes.open("w") as f:
            f.write(f"{m} {count}\n")
            for present, absent in checker.classes:
                assert (present & absent) == 0 and (present | absent) < 1 << m
                first = (present & -present).bit_length() - 1
                x, y = edges[first]
                # A nonstar forced subset cannot extend to a row or column star.
                assert present & ~checker.row[x] and present & ~checker.col[y]
                total += 1 << (m - (present | absent).bit_count())
                chunks = [(bits >> (64 * j)) & ((1 << 64) - 1) for bits in (present, absent) for j in range(words)]
                f.write(" ".join(map(str, chunks)) + "\n")
        assert total + checker.terminal == 1 << m
        info = json.loads(subprocess.check_output([exe, cubes], env=dict(os.environ, OMP_NUM_THREADS=str(workers))))
        assert info["classes"] == count and info["overlaps"] == 0 and info["pairs"] == count * (count - 1) // 2
        print(f"{name}: {count:,} disjoint initial classes, all 2^{m} subsets accounted for.", flush=True)


def check_shard(work, python, name, mode, shard, classes):
    folder = work / f"{name}_{mode}_{shard:02}"
    folder.mkdir()
    selection = folder / "classes.txt"
    selection.write_text(" ".join(map(str, classes)) + "\n")
    histogram = folder / "histogram.json"
    graph, order, factors = (DATA / f"{name}_refine_{key}.txt"
                             for key in ("graph", "order", "factors"))
    # The only producer settings are those defining the selected historical tree.
    env = {k: v for k, v in os.environ.items() if k in ("PATH", "LD_LIBRARY_PATH", "TMPDIR")}
    env.update(CLASS_SELECTION=str(selection), FOURTH_DEPTH="3", FOURTH_FREE_LIMIT="4")
    depth = "60"
    if mode == "main":
        depth = "360"
        env.update(MIN_REFINE_COST="1000000", AUG_DEPTH="32", AUG_LONG_PATHS="1", RETRY_DEPTH="1")
    producer = [work / "generate", graph, order, factors, depth, "1", "0", "0", histogram]
    record = folder / "checked.json"
    checker = [python, "-B", HERE / "check_shard.py", "--graph", graph, "--order-file", order,
               "--histogram", histogram, "--selection", selection, "--out", record]
    with (folder / "producer.log").open("w") as log:
        with subprocess.Popen(producer, env=env, stdout=subprocess.PIPE, stderr=log) as proc:
            try:
                subprocess.run(checker, stdin=proc.stdout, stdout=subprocess.DEVNULL, check=True)
            finally:
                proc.stdout.close()
            if proc.wait():
                raise RuntimeError(f"{folder.name}: generator failed\n{(folder / 'producer.log').read_text()[-1500:]}")
    checked = json.loads(record.read_text())
    if checked["classes_total"] != CLASS_COUNTS[name] or checked["exact_expected_classes"] != len(classes):
        raise ValueError(f"{folder.name}: incorrect class count")
    summed = subprocess.check_output([work / "sum", histogram, work / f"{name}_factors.txt",
                                      str(checked["histogram_rows"])], stderr=subprocess.DEVNULL)
    totals = json.loads(summed)
    if sum(totals["leaves"]) != checked["leaf_total"] or totals["rows"] != checked["histogram_rows"]:
        raise ValueError(f"{folder.name}: integer sum differs from checked witnesses")
    shutil.rmtree(folder)
    return name, totals


def prepare_factors(name, work):
    # Route B uses graded extension errors at its nineteen anchors. Route A
    # uses coarse errors, including at their common anchor 2^52.
    data = [(DATA / f"{name}_factors.txt").read_text().splitlines(),
            (HIGH_DATA / f"{name}_factors.txt").read_text().splitlines()]
    nlow, n, degree, rows = map(int, data[0][0].split())
    nhigh, *shape = map(int, data[1][0].split())
    assert nlow == 19 and nhigh == len(HIGH_FLOORS) and shape == [n, degree, rows]
    assert [int(x) for x in data[1][1::2]] == list(HIGH_FLOORS)
    header = f"{nlow + nhigh} {n} {degree} {rows}"
    (work / f"{name}_factors.txt").write_text(
        "\n".join([header, *data[0][1:], *data[1][1:]]) + "\n")


def rebuild(workers, python=None):
    if workers < 1:
        raise ValueError("Choose at least one worker")
    python = python or shutil.which("pypy3") or sys.executable
    tasks = []
    for name, count in CLASS_COUNTS.items():
        ids = list(map(int, (DATA / f"{name}_tail_classes.txt").read_text().split()))
        tail = set(ids)
        if len(tail) != len(ids) or not tail <= set(range(count)):
            raise ValueError(f"{name}: invalid tail class selection")
        for shard in range(SHARDS):
            for mode in ("main", "tail"):
                classes = [i for i in range(shard, count, SHARDS) if (i in tail) == (mode == "tail")]
                tasks.append((name, mode, shard, classes))
    degrees = range(3)
    sums = {name: [[[0, 0] for _ in degrees] for _ in range(19 + len(HIGH_FLOORS))] for name in CLASS_COUNTS}
    leaves = {name: [0, 0, 0] for name in CLASS_COUNTS}
    with tempfile.TemporaryDirectory(prefix="sarkozy-root-caps-") as folder:
        work = Path(folder)
        for name in CLASS_COUNTS:
            prepare_factors(name, work)
        check_initial_classes(work, workers)
        for source, exe, libs in (("generate_tree.cpp", "generate", []),
                                  ("sum_coefficients.cpp", "sum", ["-lgmpxx", "-lgmp", "-lz"])):
            subprocess.run(["g++", "-O3", "-std=c++17", HERE / source, *libs, "-o", work / exe], check=True)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = [pool.submit(check_shard, work, python, *task) for task in tasks]
            for count, future in enumerate(as_completed(futures), 1):
                name, partial = future.result()
                if [tab["bits"] for tab in partial["tables"]] != [*range(19), *HIGH_FLOORS]:
                    raise ValueError("Wrong anchor order")
                for k in degrees:
                    leaves[name][k] += partial["leaves"][k]
                    for j, tab in enumerate(partial["tables"]):
                        for parity in range(2):
                            sums[name][j][k][parity] += int(tab["sums"][k][parity])
                print(f"Checked {count}/{len(tasks)} shards", flush=True)
    for name in CLASS_COUNTS:
        expected = json.loads((DATA / f"{name}_sums.json").read_text())
        high = json.loads((HIGH_DATA / f"{name}_sums.json").read_text())
        assert high["bits"] == list(HIGH_FLOORS) and high["leaves"] == expected["leaves"]
        expected["tables"].extend(high["tables"])
        expected_sums = [[[int(x) for x in pair] for pair in row] for row in expected["tables"]]
        if sums[name] != expected_sums or leaves[name] != expected["leaves"]:
            raise ValueError(f"{name}: regenerated leaf counts or integer sums differ")
        print(f"{name}: {CLASS_COUNTS[name]:,} classes, {sum(leaves[name]):,} verified leaves, "
              "all 19 graded and 5 completed-root integer tables agree", flush=True)
