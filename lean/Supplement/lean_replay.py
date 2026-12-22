#!/usr/bin/env python3
"""Emit a Lean replay for a selection of complete historical classes.

Default selections include the first compressed class and the first tail class of
each cut. Run from any directory. The generated modules use only public inputs.
Use --cut, --class-file and --output for another group of complete roots. Each
output contains `accepted`, `counts` and `weights_checked`. Lean rechecks every
token and reconstructs the six integer parity sums at all nineteen anchors.

For groups longer than --segment-tokens, the emitter writes consecutive fragments
with literal machine states at the boundaries. A fragment can end inside a tree.
Its pending children carry through to the next fragment. The kernel checks both
the individual fragment totals and their equality to the whole-tree GMP totals.
"""

import argparse
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
from collections import Counter

SUPPLEMENT = Path(__file__).resolve().parent
HERE = SUPPLEMENT.parents[1] / "certificates" / "root_caps"
DATA = HERE / "data"
COUNTS = {"LL20": 109200, "LL22": 92484}


def key(present, edges):
    """Recover the canonical F3 root key in column-major coordinates."""
    chosen = [e for i, e in enumerate(edges) if present >> i & 1]
    x, y = chosen[0]
    first = 64*y + x
    disjoint = [(a, b) for a, b in chosen if a != x and b != y]
    if disjoint:
        (u, v), = disjoint
        decisions = int((x, v) in chosen) + 2*int((u, y) in chosen)
        return (first << 25) + (1 << 24) + ((64*v + u) << 12) + decisions
    arm_x, = [b for a, b in chosen if a == x and b != y]
    arm_y, = [a for a, b in chosen if a != x and b == y]
    return (first << 25) + ((64*arm_x + x) << 12) + (64*y + arm_y)


def pack_leaf(tokens):
    it = iter(tokens)
    k, mult, exponent = (int(next(it)) for _ in range(3))
    if k not in (2, 3, 4) or mult != 1:
        raise ValueError("Unsupported historical witness")
    x = [int(next(it)) for _ in range(k)]
    y = [int(next(it)) for _ in range(k)]
    cx, cz = int(next(it), 16), int(next(it), 16)
    orders = [[int(next(it)) for _ in range(int(next(it)))] for _ in range(4)]
    ox, oz = orders[3] + orders[0], orders[2] + orders[1]
    if len(ox) != 36-k or len(oz) != 36-k:
        raise ValueError("Bad insertion orders")
    fields = [(k-2, 2)]
    for w in (x, y):
        fields.extend((v, 6) for v in w + [0]*(4-k))
    fields.extend([(cx, 36), (cz, 36)])
    fields.extend((v, 6) for v in ox + oz)
    rec, offset = 0, 0
    for v, width in fields:
        if not 0 <= v < 1 << width:
            raise ValueError("Out-of-range packed record field")
        rec |= v << offset
        offset += width
    groups = int(next(it))
    packed = groups
    last = -1
    factors = 0
    if not 0 < groups <= 42:
        raise ValueError("Invalid number of signature entries")
    for i in range(groups):
        code, count = int(next(it)), int(next(it))
        if not (last < code and (0 <= code <= 20 or 80 <= code <= 100) and 0 < count <= 68):
            raise ValueError("Invalid histogram entry")
        packed |= (code + (count << 7)) << (6 + 14*i)
        last = code
        factors += count
    if next(it, None) is not None or factors != 2*(36-k):
        raise ValueError("Wrong factor multiplicity")
    return 4*rec + 2, (k, exponent, packed)


def read_classes(stream):
    """Read complete binary trees and emit present child first, as the Lean checker requires."""
    edges = []

    def node():
        tok = next(stream).split()
        tag, p, a = tok[0], int(tok[1], 16), int(tok[2], 16)
        if tag == "L":
            return p, a, [pack_leaf(tok[3:])]
        if tag != "I":
            raise ValueError("Expected a leaf or an internal node")
        p1, a1, t1 = node()
        p2, a2, t2 = node()
        if a1 != a:
            p1, a1, t1, p2, a2, t2 = p2, a2, t2, p1, a1, t1
        d = p1 ^ p
        if d <= 0 or d & (d-1) or (p1, a1, p2, a2) != (p | d, a, p, a | d) or d & (p | a):
            raise ValueError("Children do not split one free edge")
        x, y = edges[d.bit_length()-1]
        return p, a, [(4*(64*y+x)+1, None), *t1, *t2]

    for line in stream:
        tok = line.split()
        if tok[0] == "e":
            if int(tok[1]) != len(edges):
                raise ValueError("Invalid edge numbering")
            edges.append((int(tok[2]), int(tok[3])))
        elif tok[0] == "C":
            cid, p, a = int(tok[1]), int(tok[2], 16), int(tok[3], 16)
            p0, a0, body = node()
            if (p, a) != (p0, a0) or next(stream).split() != ["E", str(cid)]:
                raise ValueError("Incomplete class")
            yield cid, key(p, edges), 1 << (len(edges)-(p | a).bit_count()), body


def regenerate(cut, ids, work, generator, summer):
    tail = set(map(int, (DATA / f"{cut}_tail_classes.txt").read_text().split()))
    accepted = []
    sums = [[0]*6 for _ in range(19)]
    for is_tail in (False, True):
        chosen = [i for i in ids if (i in tail) == is_tail]
        if not chosen:
            continue
        selection = work / "classes"
        selection.write_text(" ".join(map(str, chosen)))
        env = {k: os.environ[k] for k in ("PATH", "TMPDIR", "LD_LIBRARY_PATH") if k in os.environ}
        env.update(CLASS_SELECTION=str(selection), FOURTH_DEPTH="3", FOURTH_FREE_LIMIT="4")
        if not is_tail:
            env.update(MIN_REFINE_COST="1000000", AUG_DEPTH="32", AUG_LONG_PATHS="1", RETRY_DEPTH="1")
        histogram = work / "histogram"
        with (work / "generator.log").open("w") as log:
            with subprocess.Popen([generator, *(DATA / f"{cut}_refine_{n}.txt"
                    for n in ("graph", "order", "factors")), "60" if is_tail else "360",
                    "1", "0", "0", histogram], env=env, stdout=subprocess.PIPE, text=True, stderr=log) as proc:
                try:
                    entries = list(read_classes(proc.stdout))
                finally:
                    proc.stdout.close()
                if proc.wait():
                    raise RuntimeError(f"{cut} generator failed\n{(work / 'generator.log').read_text()[-1500:]}")
        if sorted(r[0] for r in entries) != sorted(chosen):
            raise ValueError("Generator did not return the requested classes")
        accepted.extend(entries)
        with histogram.open() as inp:
            rows = sum(line.lstrip(", ").startswith("[") for line in inp)
        result = json.loads(subprocess.check_output([summer, histogram,
            DATA / f"{cut}_factors.txt", str(rows)]))
        if [r["bits"] for r in result["tables"]] != list(range(19)):
            raise ValueError("Wrong anchor order")
        for total, row in zip(sums, result["tables"], strict=True):
            flat = [int(value) for pair in row["sums"] for value in pair]
            if len(flat) != 6:
                raise ValueError("Wrong parity table shape")
            for i, x in enumerate(flat):
                total[i] += x
    return sorted(accepted, key=lambda entry: entry[1]), sums


def lines(values, width=6):
    return ",\n  ".join(", ".join(map(str, values[i:i+width])) for i in range(0, len(values), width))


def table_literal(table):
    return "[\n  " + ",\n  ".join("[" + ", ".join(map(str, row)) + "]" for row in table) + "]"


def row_defs(rows, scope=""):
    unique = sorted(set(rows))
    rank = {row: i for i, row in enumerate(unique)}
    entries = ",\n  ".join(f"⟨{k}, {ex}, {packed}⟩" for k, ex, packed in unique)
    lookup = lines([rank[r] for r in rows], 16)
    return f"""{scope}def dictionary : Array HistogramRow := #[
  {entries}]

{scope}def rowIndices : List ℕ := [
  {lookup}]

{scope}def rows : List HistogramRow := rowIndices.map (fun i => dictionary[i]?.getD default)
"""


def combine(xs, operator):
    """Build a balanced expression, preserving token and state order."""
    if len(xs) == 1:
        return xs[0]
    mid = len(xs)//2
    return operator(combine(xs[:mid], operator), combine(xs[mid:], operator))


def segment_prices(rows, bases):
    sums = [[0]*6 for _ in bases]
    for (k, ex, packed), n in Counter(rows).items():
        groups = []
        code = packed >> 6
        for _ in range(packed & 63):
            groups.append((code & 127, (code >> 7) & 127))
            code >>= 14
        bucket = 2*(k-2) + ex%2
        for base, total in zip(bases, sums, strict=True):
            value = n << (ex//2)
            for index, count in groups:
                value *= base[index]**count
            total[bucket] += value
    return sums


def segmented_module(cut, roots, sums, namespace, limit):
    short = cut[2:]
    names = []
    sections = []
    wire = [step for _, key, _, body in roots for step in [(4*key, None), *body]]
    basis_file = (DATA / f"{cut}_factors.txt").read_text().splitlines()
    bases = [list(map(int, ln.split())) for ln in basis_file[2::2]]
    subtotals = [[0]*6 for _ in bases]
    for i in range(0, len(wire), limit):
        steps = wire[i:i+limit]
        name = f"Fragment{len(names):04d}"
        initial = names[-1] + ".finalState" if names else "(startState 0)"
        rows = [row for _, row in steps if row is not None]
        amounts = segment_prices(rows, bases)
        for aggregate, part in zip(subtotals, amounts, strict=True):
            for j, value in enumerate(part):
                aggregate[j] += value
        sections.append(f"""namespace {name}

def tokens : List ℕ := [
  {lines([tok for tok, _ in steps])}]

{row_defs(rows)}
noncomputable def finalState : St := stateAfter% (run {cut} tokens {initial})

theorem checked : Segment {cut} profileKey {initial} finalState tokens
    ((rows.map HistogramRow.expand).map profileKey) := by
  exact ⟨by rfl, by decide +kernel⟩

def subtotals : List (List ℕ) := {table_literal(amounts)}

theorem prices : (factors .ll{short}).map (fun a => projectedWeights a rows) =
    subtotals := by decide +kernel

end {name}
""")
        names.append(name)
    if subtotals != sums:
        raise ValueError("Fragment price tables do not add to the independent GMP totals")
    append = lambda x,y: f"({x} ++ {y})"
    tokens = combine([n+".tokens" for n in names], append)
    rowlist = combine([n+".rows" for n in names], append)
    checked = combine([n+".checked" for n in names], lambda x,y: f"({x}.append {y})")
    joined = "\n".join(sections)
    last_state = names[-1] + ".finalState"
    keys = ", ".join(str(r[1]) for r in roots)
    ids = ", ".join(str(r[0]) for r in roots)
    subtotal_names = ", ".join(n+".prices" for n in names)
    nleaf = sum(row is not None for _, row in wire)
    return f"""module

public import Supplement.PartitionDataSegment

/-! Historical {cut} classes {ids}. Generated by `lean/Supplement/lean_replay.py`. -/

@[expose] public section

namespace Sarkozy.Supplement.PartitionData.{namespace}

open Sarkozy.F3Kernel Sarkozy.HistoricalSegments Sarkozy.Supplement.AnchorPrice

set_option maxRecDepth {max(10000, len(wire) + 1000)}
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
set_option Elab.async false

{joined}
def tokens : List ℕ := {tokens}

def rows : List HistogramRow := {rowlist}

theorem first_token : tokens.head? = some {4*roots[0][1]} := by decide +kernel

theorem root_keys : rootKeys tokens = [{keys}] := by decide +kernel

private theorem stitched : Segment {cut} profileKey (startState 0) {last_state}
    tokens ((rows.map HistogramRow.expand).map profileKey) := by
  simpa only [tokens, rows, List.map_append] using {checked}

noncomputable def summary : Summary :=
  ⟨{last_state}.s2, {last_state}.s3, {last_state}.s4, {last_state}.cmass,
    {last_state}.nl, {last_state}.last⟩

theorem accepted : chunk {cut} 0 tokens = some summary :=
  chunk_of_run stitched.transition (by rfl) (by rfl) (by decide +kernel)

theorem last_checked : summary.last = {roots[-1][1]+1} := by decide +kernel

theorem counts : summary.nl = {nleaf} ∧ summary.mass = {sum(r[2] for r in roots)} := by decide +kernel

def expected : List (List ℕ) := {table_literal(sums)}

theorem weights_checked : (factors .ll{short}).map (fun a => replayWeights {cut} a tokens) =
    expected := by
  calc
    _ = (factors .ll{short}).map (fun a => projectedWeights a rows) :=
      List.map_congr_left fun _ _ => replayWeights_projected stitched.replay _
    _ = expected := by
      simp only [rows, projectedTables_append, {subtotal_names}]
      decide +kernel

end Sarkozy.Supplement.PartitionData.{namespace}
"""


def module(cut, roots, sums, namespace, limit):
    if sum(1 + len(r[3]) for r in roots) > limit:
        return segmented_module(cut, roots, sums, namespace, limit)
    short = cut[2:]
    ids = ", ".join(str(r[0]) for r in roots)
    toks = [str(t) for _, k, _, body in roots for t in [4*k, *(token for token, _ in body)]]
    rows = [row for r in roots for _, row in r[3] if row is not None]
    leaves = len(rows)
    last = roots[-1][1] + 1
    recursion_limit = max(10000, 2*len(toks) + 1000)
    mass = sum(r[2] for r in roots)
    keys = ", ".join(str(r[1]) for r in roots)
    token_lines = ",\n  ".join(", ".join(toks[i:i+6]) for i in range(0, len(toks), 6))
    row_lines = ",\n  ".join("["+", ".join(map(str,r))+"]" for r in sums)
    return f"""module

public import Supplement.PartitionDataProjection

/-! Historical {cut} classes {ids}. Generated by `lean/Supplement/lean_replay.py`. -/

@[expose] public section

namespace Sarkozy.Supplement.PartitionData.{namespace}

open Sarkozy.F3Kernel Sarkozy.Supplement.AnchorPrice

set_option maxRecDepth {recursion_limit}
set_option maxHeartbeats 0

def tokens : List ℕ := [
  {token_lines}]

theorem first_token : tokens.head? = some {4*roots[0][1]} := by decide +kernel

theorem root_keys : rootKeys tokens = [{keys}] := by decide +kernel

noncomputable def summary : Summary := (chunk {cut} 0 tokens).getD ⟨0,0,0,0,0,0⟩

private theorem run_checked : chunk {cut} 0 tokens = some summary ∧ summary.last = {last} ∧
    summary.nl = {leaves} ∧ summary.mass = {mass} := by decide +kernel

theorem accepted : chunk {cut} 0 tokens = some summary := run_checked.1

theorem last_checked : summary.last = {last} := run_checked.2.1

theorem counts : summary.nl = {leaves} ∧ summary.mass = {mass} := run_checked.2.2

{row_defs(rows, "private ")}
private theorem profiles_checked : (replayProfiles {cut} tokens).map profileKey =
    (rows.map HistogramRow.expand).map profileKey := by decide +kernel

/-- Exact integers independently accumulated by the historical GMP summation. -/
def expected : List (List ℕ) := [
  {row_lines}]

theorem weights_checked : (factors .ll{short}).map (fun a => replayWeights {cut} a tokens) =
    expected := by
  calc
    _ = (factors .ll{short}).map (fun a => projectedWeights a rows) :=
      List.map_congr_left fun _ _ => replayWeights_projected profiles_checked _
    _ = expected := by decide +kernel

end Sarkozy.Supplement.PartitionData.{namespace}
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cut", choices=list(COUNTS))
    group = p.add_mutually_exclusive_group()
    group.add_argument("--classes", type=int, nargs="+", help="complete compressed class IDs")
    group.add_argument("--class-file", type=Path, help="whitespace-separated complete compressed class IDs")
    p.add_argument("--namespace", help="Lean name below Sarkozy.Supplement.PartitionData")
    p.add_argument("--output", type=Path, help="output module path for a single cut")
    p.add_argument("--segment-tokens", type=int, default=1024,
                   help="maximum tokens per checked state transition (default 1024)")
    p.add_argument("--generator", type=Path, help="already compiled generate_tree.cpp executable")
    p.add_argument("--summer", type=Path, help="already compiled sum_coefficients.cpp executable")
    args = p.parse_args()
    if args.segment_tokens < 1:
        p.error("--segment-tokens must be positive")
    if (args.classes or args.class_file or args.output or args.namespace) and not args.cut:
        p.error("custom class, output or namespace options require --cut")
    if (args.classes or args.class_file or args.namespace) and not args.output:
        p.error("custom replay modules require --output")
    if args.namespace and not re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", args.namespace):
        p.error("--namespace must be a Lean identifier")
    if args.class_file:
        args.classes = list(map(int, args.class_file.read_text().split()))
        if not args.classes:
            p.error("--class-file is empty")
    with tempfile.TemporaryDirectory(prefix="root-caps-lean-") as tmp:
        work = Path(tmp)
        executables = []
        for src, binary, libs in (("generate_tree", args.generator, []),
                                  ("sum_coefficients", args.summer, ["-lgmpxx", "-lgmp", "-lz"])):
            if binary is None:
                binary = work / src
                subprocess.run(["g++", "-O3", "-std=c++17", HERE / (src + ".cpp"),
                                *libs, "-o", binary], check=True)
            executables.append(binary.resolve())
        for cut in ([args.cut] if args.cut else COUNTS):
            ids = args.classes or [0, int((DATA / f"{cut}_tail_classes.txt").read_text().split()[0])]
            if len(ids) != len(set(ids)) or not all(0 <= i < COUNTS[cut] for i in ids):
                p.error("class IDs must be distinct and in range")
            roots, sums = regenerate(cut, ids, work, *executables)
            path = args.output or SUPPLEMENT / f"PartitionData{cut[2:]}.lean"
            namespace = args.namespace or (path.stem if args.output else cut + "Replay")
            if not re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", namespace):
                p.error("provide --namespace for a filename that is not a Lean identifier")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(module(cut, roots, sums, namespace, args.segment_tokens))
            print(f"{cut}: {len(roots)} roots, wrote {path}", flush=True)


if __name__ == "__main__":
    main()
