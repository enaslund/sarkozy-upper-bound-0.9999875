#!/usr/bin/env python3
"""Recompute the physical soft nine-label comparisons and their two subset partitions."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [
    str(HERE.parent / name) for name in ("dense_support", "tail_repairs", "root_caps")
]
from graph_counts import counts
from interval import Iv, iv, maximum as largest
from prices import adjacency, check_matrix, coarse, frame, graded, stars
from tail_geometry import PATS, ROT, base


def physical_records():
    patterns = [s for s in PATS if s[0] in "FE"]
    for a, b in product(patterns, repeat=2):
        kind = a[0] + b[0]
        if kind == "EE":
            continue
        vertices, edges = base(kind)
        index = {v: i for i, v in enumerate(sorted(vertices))}
        n = len(index)
        assert n == 9
        keys = range(n)
        half = tuple(sorted((index[x], index[y]) for x, y in edges))
        assert all(i != j and (j, i) not in half for i, j in half)
        old = tuple(
            tuple(int((i, j) in half) - int((j, i) in half) for j in keys) for i in keys
        )
        # The six queries go from layer zero at (0,v) to layer one at (rot 0,rot v).
        queries = {
            (index[PATS[a][0], PATS[b][v]], index[PATS[a][ROT(0)], PATS[b][ROT(v)]])
            for v in range(6)
        }
        if all(old[i][j] == 1 for i, j in queries):
            continue
        assert all(
            i != j and (j, i) not in queries and old[i][j] >= 0 for i, j in queries
        )
        yield (
            a + b,
            kind.translate(str.maketrans("FE", "DS")),
            half,
            old,
            frozenset(queries),
        )


def paper_tables():
    text = (ROOT / "paper/sections/26a_upper_refinements.tex").read_text()
    text = text.split("prop:upper-soft-nine}", 1)[1].split("prop:upper-ss-six}", 1)[0]
    tables = re.findall(r"\\begin\{array\}[^\n]+\n(.*?)\\end\{array\}", text, re.S)
    assert len(tables) == 3
    records = {}
    for state in ("DD", "DS", "SD"):
        rows = []
        for table in tables:
            line = next(
                line
                for line in table.splitlines()
                if line.startswith(r"\mathrm{" + state + "}")
            )
            rows.append(
                [F(v.rstrip(".").strip()) for v in line.split(r"\\")[0].split("&")[1:]]
            )
        (count, cap_s, cap_a), (beta, size, ks, ka), (per_s, per_a) = rows
        records[state] = (count, cap_s, cap_a, beta, size, ks, ka, per_s, per_a)
    return records


def graph_input(edges, adj):
    lines = [f"{len(adj)} {len(edges)}"]
    lines.extend(f"{i} {j} {soft}" for i, j, soft in edges)
    lines.extend(" ".join(str(int(j in row)) for j in range(len(adj))) for row in adj)
    return "\n".join(lines) + "\n"


@lru_cache(maxsize=None)
def partition(executables, graph):
    results = [
        json.loads(
            subprocess.run(
                [exe], input=graph, check=True, text=True, stdout=subprocess.PIPE
            ).stdout
        )
        for exe in executables
    ]
    assert results[0] == results[1], "partitions disagree"
    result = results[0]
    size = int(graph.splitlines()[0].split()[1])
    assert (
        result["subsets"]
        == 2**size
        == sum(result["stars"].values()) + result["two"] + result["three"]
    )
    for k, label in ((2, "two"), (3, "three")):
        assert (
            sum(c for grade, _, _, _, c in result["histogram"] if grade == k)
            == result[label]
        )
    return result


def census_test(executables):
    """A full 3x3 uses the cubic primitive once. Removing any edge makes it unavailable."""
    edges = list(product(range(3), repeat=2))
    adj = [set() for _ in range(3)]
    for removed in [None, *edges]:
        graph = graph_input([(i, j, 0) for i, j in edges if (i, j) != removed], adj)
        result = partition(executables, graph)
        assert sum(c for k, _, v, _, c in result["histogram"] if v == 6) == int(
            removed is None
        )


def collision(matrix, adj, r):
    """Cross-collision error with the old or softened Boolean supergraph."""
    n = len(matrix)
    columns = [{i for i in range(n) if matrix[i][j]} for j in range(n)]
    num, den, total = iv(1), iv(1), iv(0)
    for i, neighbors in enumerate(adj):
        d, t = len(neighbors), len(columns[i])
        num *= 1 + coarse(d + t, 2 * n, r)
        den *= 1 - coarse(d, n, r)
        total += (
            sum(
                2
                ** (t - int(j in columns[i]) + sum(j in columns[k] for k in neighbors))
                for j in range(n)
            )
            * r**2
        )
    x = iv(2 ** max(map(len, adj))).sqrt() * total
    assert (x / 3).lt(1)
    return num / den * (total + x**2 / (2 * (1 - x / 3)))


@lru_cache(maxsize=None)
def compare(half, old, queries, beta, support, ks, ka, executables):
    n = len(old)
    keys = range(n)
    adj = adjacency(n, half)
    new = [[beta * v for v in row] for row in old]
    for i, j in queries:
        new[i][j], new[j][i] = 1, 0
    assert all(new[i][j] == 1 for i, j in queries)
    assert sum(bool(v) for row in new for v in row) == support
    unit = F(1)
    zero = [[F(0)] * n for _ in keys]
    check_matrix(old, [(unit, new)], ks, ka)
    # Old is self-adjoint, including its higher stars, so a zero skew matrix is exact.
    star_old = stars(old)
    assert all(old[i][j] == -old[j][i] for i, j in product(keys, repeat=2))
    assert all(
        c == star_old.get((1 - side, i, s), 0) for (side, i, s), c in star_old.items()
    )
    check_matrix(zero, [(unit, old)], F(4), F(1))
    p = 2**47
    r = 1 / iv(p).sqrt()
    gamma = frame(adj, {s for mat in (old, new) for _, _, s in stars(mat)}, r)
    half_counts = counts(n, half, (), p)
    channels = {}
    subset_total = cubic_total = 0
    for label, matrix, cap in (("old", old, F(4)), ("new", new, F(4) + ks + ka)):
        edges = [
            (i, j, int(abs(matrix[i][j]) != 1))
            for i, j in product(keys, repeat=2)
            if matrix[i][j]
        ]
        assert all(abs(matrix[i][j]) in (1, beta) for i, j, _ in edges)
        result = partition(executables, graph_input(edges, adj))
        subset_total += result["subsets"]
        lower = 1 - graded(max(map(len, adj)), n - 1, r)
        nonstar = iv(0)
        for k, e, v, s, c in result["histogram"]:
            assert k in (2, 3) and v in (1, 2, 6) and c > 0
            cubic_total += c if v == 6 else 0
            nonstar += c * beta**s * v * iv(2**e).sqrt() * (r / lower) ** k
        rem = nonstar + largest(
            collision(m, adj, r) for m in (matrix, list(zip(*matrix)))
        )
        by_side = [F(0), F(0)]
        second = F(0)
        for (side, _, leaves), c in stars(matrix).items():
            if len(leaves) == 2:
                second += abs(c)
            else:
                by_side[side] += abs(c) * (len(leaves) - 1)
        eps = second * r**2 + sum(by_side) * r + rem
        assert eps.lt(F(1, 2))
        z = 1 - eps
        centered = (gamma * cap * r + rem) / z
        marginal = (max(by_side) * r + rem) / z
        internal = set(half) | {(i + n, j + n) for i, j in half}
        all_edges = tuple(sorted(internal | {(i, j + n) for i, j, _ in edges}))
        full = counts(2 * n, all_edges, (), p)
        logs = []
        for side in (0, 1):
            cond = counts(2 * n, all_edges, tuple(range(n * side, n * (side + 1))), p)
            logs.extend(
                (
                    cond["lower"] + half_counts["lower"] + full["upper"],
                    cond["upper"] + half_counts["upper"] + full["lower"],
                )
            )
        channels[label] = (
            rem,
            z,
            centered,
            marginal,
            largest(logs).exp(),
            eps * centered,
        )

    rem0, _, c0, u0, ratio0, norm0 = channels["old"]
    rem1, z1, c1, u1, ratio1, norm1 = channels["new"]
    rho = ratio1 * (c1 + u1**2)
    rho_i = ratio1 * (rem1 / z1 + u1**2)
    assert rho_i.hi <= rho.lo and rho.lt(F(1, 2))
    defect = ratio0 * ratio1 - 1
    kinf = iv(2 ** int(support)).sqrt() * ratio1 / z1.sqrt()
    h2 = (1 + rho_i) * ratio1.sqrt() * (u0 + u1)
    bound_f = 2 * defect + kinf * rho_i * h2 / (1 - rho_i**2)
    assert (2 * bound_f).lt(1)
    common = rem1 + norm1 + 2 * bound_f * (c1 + u1)
    sym = ratio0 * (gamma * ks * r + rem0 + norm0 + common) / r
    skew = ratio0 * (gamma * ka * r + common) / r
    old_full = ratio0 * (c0 + u0**2)
    new_full = old_full + (sym + skew) * r
    assert new_full.lt(F(1, 2)) and ((old_full**2 + new_full**2) / r).hi < min(
        sym.lo, skew.lo
    )
    return sym, skew, subset_total, cubic_total


def main():
    if not __debug__:
        raise SystemExit(
            "Run without Python's -O flag to enable certificate assertions"
        )
    tables = paper_tables()
    rows = Counter()
    totals = defaultdict(lambda: [iv(0), iv(0)])
    subsets = cubic = 0
    with tempfile.TemporaryDirectory() as temp:
        executables = []
        for path in sorted(HERE.glob("partition_*.cpp")):
            exe = str(Path(temp) / path.stem)
            subprocess.run(
                [
                    os.environ.get("CXX", "g++"),
                    "-std=c++17",
                    "-O3",
                    str(path),
                    "-o",
                    exe,
                ],
                check=True,
            )
            executables.append(exe)
        assert len(executables) == 2
        executables = tuple(executables)
        census_test(executables)
        for rec, state, half, old, queries in physical_records():
            _, _, _, beta, support, ks, ka, per_s, per_a = tables[state]
            sym, skew, masks, ncubic = compare(
                half, old, queries, beta, support, ks, ka, executables
            )
            assert sym.lt(per_s) and skew.lt(per_a), (rec, sym.hi, skew.hi)
            totals[state][0] += sym
            totals[state][1] += skew
            rows[state] += 1
            subsets += masks
            cubic += ncubic
        assert rows == {"DD": 6, "DS": 4, "SD": 6}
        for state, (s, a) in totals.items():
            count, cap_s, cap_a, *_ = tables[state]
            assert count == rows[state] and s.lt(cap_s) and a.lt(cap_a)
            print(f"{state}: {count} records, S < {cap_s}, A < {cap_a}.")
        assert subsets == 5857280 and cubic == 0
        print(
            f"{subsets:,} old/new subsets across 16 physical records. {cubic} charged with the cubic primitive."
        )


if __name__ == "__main__":
    main()
