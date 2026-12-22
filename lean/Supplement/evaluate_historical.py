#!/usr/bin/env python3
"""Evaluate both the token transitions and all 144 physical profile prices in Lean.

A complete run compares the total of every grid entry, all leaves and the Boolean
mass with the published cut. Kernel replay of the same tokens is available
separately through check_historical_spans.py.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import assemble_replay
import compact_historical
import lean_replay


HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
DRIVER = HERE / "RunHistoricalProfiles.lean"


def published(cut):
    grids = []
    counts = []
    for name in ("root_caps", "high_roots"):
        ref = json.loads((lean_replay.HERE.parent / name / "data" / f"{cut}_sums.json").read_text())
        grids.extend([[int(v) for pair in row for v in pair] for row in ref["tables"]])
        counts.append(sum(ref["leaves"]))
    if len(grids) != 24 or any(len(row) != 6 for row in grids) or counts[0] != counts[1]:
        raise ValueError("invalid reference grid")
    return grids, counts[0]


def provenance(cut, size, roots, executable=None):
    paths = [Path(__file__), DRIVER, LEAN / "lean-toolchain", LEAN / "lake-manifest.json",
             Path(lean_replay.__file__), Path(assemble_replay.__file__), Path(compact_historical.__file__),
             lean_replay.HERE / "generate_tree.cpp", lean_replay.HERE / "sum_coefficients.cpp"]
    paths += [HERE / (name + ".lean") for name in
              ("HistoricalExecutable", "HistoricalExecutableProfiles", "HistoricalExecutablePrices",
               "PartitionDataProjection", "PartitionDataProfile", "AnchorPrice", "SelectedUpperRootHistoricalHighData")]
    paths += [LEAN / "Sarkozy/F3Kernel" / (name + ".lean") for name in ("Checker", cut+"Consts")]
    for name in ("root_caps", "high_roots"):
        folder = lean_replay.HERE.parent / name / "data"
        paths += sorted(folder.glob(cut+"_*.txt")) + [folder / (cut+"_sums.json")]
    paths.append(lean_replay.DATA / "anchors.json")
    if executable is not None:
        paths += [LEAN / "HistoricalNativeCli.lean", LEAN / "lakefile.lean",
                  *(HERE / (name + ".lean") for name in
                    ("HistoricalNativeCore", "HistoricalNativeBases", "HistoricalNativeTotals",
                     "HistoricalNativeAgreement", "HistoricalNativeGrid"))]
    files = {str(p.relative_to(LEAN.parent)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    order = "\n".join(f"{r.identifier}/{r.key}/{r.mass}" for r in roots)
    binary_hash = None
    if executable is not None:
        with executable.open("rb") as binary:
            binary_hash = hashlib.file_digest(binary, "sha256").hexdigest()
    return dict(cut=cut, classes_per_batch=size, inputs=files,
                engine="interpreter" if executable is None else "native",
                executable_sha256=binary_hash,
                root_order_sha256=hashlib.sha256(order.encode()).hexdigest())


def save(path, obj):
    temp = path.with_suffix(".new")
    temp.write_text(json.dumps(obj, separators=(",", ":"), sort_keys=True)+"\n")
    temp.replace(path)


def validate(record, roots, lo):
    if (record["lo"], record["hi"], record["roots"], record["mass"]) != (
            lo, roots[-1].key+1, len(roots), sum(r.mass for r in roots)):
        raise ValueError("physical keys, class count or mass differ from the ordered partition")
    if (not isinstance(record["leaves"], int) or record["leaves"] < len(roots)
            or record["tokens"] != 2*record["leaves"] or not 1 <= record["profiles"] <= record["leaves"]):
        raise ValueError("invalid complete binary forest counts")
    if len(record["prices"]) != 24 or any(len(row) != 6 or
            any(type(v) is not int or v < 0 for v in row) for row in record["prices"]):
        raise ValueError("invalid 24 by 6 integer price table")


def evaluate(task):
    idx, roots, lo, cut, directory, tools, runner = task
    path = directory / f"batch-{idx:06d}.json"
    if path.exists():
        record = json.loads(path.read_text())
        if record["cut"] != cut:
            raise ValueError("receipt belongs to another cut")
        validate(record, roots, lo)
        return idx, record
    with tempfile.TemporaryDirectory(dir=directory, prefix="evaluating-") as temp:
        work = Path(temp)
        entries, native_low = lean_replay.regenerate(cut, [r.identifier for r in roots], work, *tools)
        if [(a,b,c) for a,b,c,_ in entries] != [(r.identifier,r.key,r.mass) for r in roots]:
            raise ValueError("producer changed the physical class headers")
        tokens = work / "tokens"
        with tokens.open("w") as f:
            for _, key, _, tree in entries:
                print(4*key, file=f)
                for t,row in tree:
                    print(t, *(row or ()), file=f)
        del entries
        result = subprocess.run([*runner, cut, str(lo), str(tokens)],
                                cwd=LEAN, text=True, stdout=subprocess.PIPE, check=True)
        record = json.loads(result.stdout)
        if record["cut"] != cut or record["prices"][:19] != native_low:
            raise ValueError("Lean evaluation disagrees with the independent low-grid GMP sums")
        validate(record, roots, lo)
        save(path, record)
        return idx, record


def run(cut, directory, size, start, stop, jobs, runner, executable=None):
    directory.mkdir(parents=True, exist_ok=True)
    roots, mass = assemble_replay.enumerate_roots(cut)
    assemble_replay.compare_reference(cut, roots)
    total = (len(roots)+size-1)//size
    stop = total if stop is None else stop
    if not 0 <= start < stop <= total:
        raise ValueError(f"expected batch range inside [0,{total})")
    with (directory / ".lock").open("a") as lock, tempfile.TemporaryDirectory(dir=directory, prefix="bin-") as tmp:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        manifest = directory / "inputs.json"
        signature = provenance(cut, size, roots, executable)
        if manifest.exists():
            if json.loads(manifest.read_text()) != signature:
                raise ValueError("inputs changed since the saved receipts")
        elif any(directory.glob("batch-*.json")):
            raise ValueError("found receipts without a matching input manifest")
        else:
            save(manifest, signature)
        executables = compact_historical.binaries(Path(tmp))
        groups = [(j, roots[j*size:(j+1)*size], roots[j*size-1].key+1 if j else 0,
                   cut, directory, executables, runner) for j in range(start, stop)]
        grids = [[0]*6 for _ in range(24)]
        leaves = checked_mass = 0
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            for idx, record in pool.map(evaluate, groups, chunksize=1):
                leaves += record["leaves"]
                checked_mass += record["mass"]
                for sums,row in zip(grids,record["prices"],strict=True):
                    for k,n in enumerate(row):
                        sums[k] += n
                print(f"{cut} batch {idx+1}/{total}, {record['leaves']:,} leaves, "
                      f"{leaves:,} leaves in this interval", flush=True)
        if start == 0 and stop == total:
            ref, count = published(cut)
            if count != leaves or checked_mass != mass or ref != grids:
                raise ValueError("published leaf count, nonstar mass or integer prices differ")
            print(f"{cut} complete: all {len(roots):,} ordered classes, {leaves:,} leaves, "
                  "full Boolean nonstar mass and 144 exact prices agree.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cut", required=True, choices=lean_replay.COUNTS)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--classes-per-batch", type=int, default=256)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, help="exclusive end batch")
    parser.add_argument("--engine", choices=("native", "interpreter"), default="native",
                        help="compiled Lean or the reference Lean interpreter (default: native)")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if min(args.jobs,args.classes_per_batch) < 1:
        parser.error("batch size and number of workers must be positive")
    import sys
    sys.path.insert(0, str(LEAN / "scripts"))
    from release_build import build_lock
    lake = os.environ.get("LAKE", "lake")
    executable = LEAN / ".lake/build/bin/historicalProfiles" if args.engine == "native" else None
    targets = ["historicalProfiles", "Supplement.HistoricalNativeGrid"] if executable else ["Supplement.HistoricalExecutablePrices"]
    with build_lock():
        subprocess.run([lake, "build", *targets], cwd=LEAN, check=True)
    runner = [str(executable)] if executable else [lake, "env", "lean", "--run", str(DRIVER)]
    run(args.cut, args.output.resolve(), args.classes_per_batch, args.start, args.stop,
        args.jobs, runner, executable)


if __name__ == "__main__":
    main()
