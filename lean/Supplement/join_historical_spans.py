#!/usr/bin/env python3
"""Assemble ordered, kernel-checked historical spans with a bounded-depth tree."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import tempfile
import time

import check_historical_spans as checker
import compact_historical
import lean_replay


@dataclass
class Node:
    start: int
    stop: int
    lo: int
    hi: int
    mass: int
    module: str
    obj: Path
    low: list
    high: list


def add(a, b):
    return [[x+y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


def leaf(idx, cut, packets, verified, wait):
    name = f"{cut}Span{idx:06}"
    record = verified/(name+".checked.json")
    while not record.exists():
        if not wait:
            raise ValueError(f"kernel receipt for batch {idx} is missing")
        time.sleep(15)
    r = json.loads(record.read_text())
    packet = packets/f"batch-{idx:06}.sroot.xz"
    obj = verified/(name+".olean")
    if r["packet"] != checker.digest(packet) or r["olean"] != checker.digest(obj):
        raise ValueError(f"verified span {idx} changed")
    packet_cut, roots = compact_historical.decode(packet.read_bytes())
    if packet_cut != cut or roots[-1][1]+1 != r["hi"] or roots[0][1] < r["lo"]:
        raise ValueError(f"invalid endpoints in span {idx}")
    low = compact_historical.tables(cut, roots)
    rows = [row for _, _, _, body in roots for _, row in body if row is not None]
    book = lean_replay.HERE.parent/"high_roots"/"data"/f"{cut}_factors.txt"
    bases = [list(map(int, row.split())) for row in book.read_text().splitlines()[2::2]]
    high = lean_replay.segment_prices(rows, bases)
    return Node(idx, idx+1, r["lo"], r["hi"], sum(x[2] for x in roots), name, obj, low, high)


def join(left, right, cut, out, lean, env):
    if left.stop != right.start or left.hi != right.lo:
        raise ValueError("only consecutive ordered spans may be joined")
    name = f"{cut}Join{left.start:06}To{right.stop:06}"
    node = Node(left.start, right.stop, left.lo, right.hi, left.mass+right.mass, name, out/(name+".olean"),
                add(left.low, right.low), add(left.high, right.high))
    cname = "."+cut.lower()
    a, b = left.module, right.module
    src = f"""module

public import Supplement.SelectedUpperRootHistoricalSpan
import {a}
import {b}

namespace Sarkozy.Supplement.PartitionData.{name}
open Sarkozy.HistoricalAssembly Sarkozy.HistoricalHigh

@[expose] public def expected : List (List ℕ) := {lean_replay.table_literal(node.low)}
@[expose] public def highRows : List (List ℕ) := {lean_replay.table_literal(node.high)}

set_option maxRecDepth 10000
set_option maxHeartbeats 0
private theorem sum_low : ∀ j i p, add (rowTable {a}.expected) (rowTable {b}.expected) j i p =
    rowTable expected j i p := by decide +kernel
private theorem sum_high : ∀ j i p, highTable {a}.highRows j i p + highTable {b}.highRows j i p =
    highTable highRows j i p := by decide +kernel

public theorem checked_span : Span {cname} {node.lo} {node.hi} {node.mass} (rowTable expected) (highTable highRows) := by
  have h := {a}.checked_span.join {b}.checked_span
  have hl : add (rowTable {a}.expected) (rowTable {b}.expected) = rowTable expected :=
    funext fun j => funext fun i => funext fun p => sum_low j i p
  have hh : (fun j i p => highTable {a}.highRows j i p + highTable {b}.highRows j i p) = highTable highRows :=
    funext fun j => funext fun i => funext fun p => sum_high j i p
  rw [hl,hh] at h
  exact h

end Sarkozy.Supplement.PartitionData.{name}
"""
    record = out/(name+".checked.json")
    deps = [checker.digest(left.obj), checker.digest(right.obj), checker.sha256(src.encode()).hexdigest()]
    if node.obj.exists() and record.exists() and json.loads(record.read_text()) == [deps, checker.digest(node.obj)]:
        return node
    with tempfile.TemporaryDirectory(prefix=name+"-", dir=out) as tmp:
        work = Path(tmp)
        (work/(name+".lean")).write_text(src)
        arts = {a:[[str(left.obj)], []], b:[[str(right.obj)], []]}
        checker.call_lean(lean, work, name, arts, env)
        (work/(name+".olean")).replace(node.obj)
    checker.write_json(record, [deps, checker.digest(node.obj)])
    print(f"{name} covers batches [{left.start}, {right.stop})", flush=True)
    return node


def closing_source(cut, node, name):
    chart = {"LL20": "chamber", "LL22": "layer"}[cut]
    c = "." + cut.lower()
    return f"""module

public import Supplement.SelectedUpperRootHistoricalGrid
import {node.module}

namespace Sarkozy.Supplement.PartitionData.{name}
open Sarkozy.HistoricalAssembly Sarkozy.HistoricalHigh
open Sarkozy.RecordInduction.UpperPrime.RootFrame.HistoricalGrid

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem paid_of_span
    (s : Span {c} {node.lo} {node.hi} {node.mass}
      (rowTable {node.module}.expected) (highTable {node.module}.highRows)) :
    Paid .{chart} := by
  have hm : gapMass {c} = {node.mass} :=
    (congrArg (· - headMass {c}) Sarkozy.HistoricalFull.FourColumns.{cut}_remainingMass).trans (by decide +kernel)
  have physical := Eq.mp (congrArg (fun m => Span {c} {node.lo} {node.hi} m
    (rowTable {node.module}.expected) (highTable {node.module}.highRows)) hm.symm) s
  refine ⟨{node.hi}, rowTable {node.module}.expected, highTable {node.module}.highRows, physical, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

public theorem paid : Paid .{chart} := paid_of_span {node.module}.checked_span

end Sarkozy.Supplement.PartitionData.{name}
"""


def close_gap(cut, node, out, lean, env):
    name = cut + "HistoricalGap"
    source = closing_source(cut, node, name)
    arts = {node.module: [[str(node.obj)], []]}
    with tempfile.TemporaryDirectory(prefix=name+"-", dir=out) as tmp:
        work = Path(tmp)
        (work/(name+".lean")).write_text(source)
        checker.call_lean(lean, work, name, arts, env)
        check = f"module\nimport {name}\n#print axioms Sarkozy.Supplement.PartitionData.{name}.paid\n"
        (work/"Check.lean").write_text(check)
        checker.call_lean(lean, work, "Check", {name: [[str(work/(name+".olean"))], []]}, env, output=False)
        inventory = " ".join((work/"Check.log").read_text().split())
        if not inventory.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]"):
            raise ValueError("unexpected transitive axiom inventory: "+inventory)
        (work/(name+".lean")).replace(out/(name+".lean"))
        (work/(name+".olean")).replace(out/(name+".olean"))
    print(inventory, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packets", type=Path, required=True)
    parser.add_argument("--verified", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, required=True)
    parser.add_argument("--wait", action="store_true")
    parser.add_argument("--close-gap", action="store_true",
                        help="also prove HistoricalGrid.Paid for this cut; requires the entire outstanding span")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    if not 0 <= args.start < args.stop:
        parser.error("invalid batch range")
    path = args.output.resolve()
    path.mkdir(exist_ok=True, parents=True)
    cut = json.loads((args.packets/"manifest.json").read_text())["cut"]
    lean = str(Path(shutil.which(args.lean) or args.lean).resolve())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(Path(x).resolve()) for x in env["LEAN_PATH"].split(os.pathsep))
    # Earlier releases started the requested range at class 80. The current
    # Paid theorem already includes the first 96 classes. Close the current
    # gap from its exact physical key, even for a longer supplied replay.
    head_end = {"LL20": 50855937, "LL22": 50880513}[cut]
    stack = []
    for idx in range(args.start, args.stop):
        node = leaf(idx, cut, args.packets, args.verified.resolve(), args.wait)
        if args.close_gap and not stack:
            if node.hi <= head_end:
                continue
            if node.lo != head_end:
                raise ValueError(f"the gap proof needs a batch starting at physical key {head_end}, got [{node.lo},{node.hi})")
        while stack and (stack[-1].stop-stack[-1].start) == node.stop-node.start:
            node = join(stack.pop(), node, cut, path, lean, env)
        stack.append(node)
    if not stack:
        raise ValueError("the supplied range lies entirely inside the checked prefix")
    node = stack.pop()
    while stack:
        node = join(stack.pop(), node, cut, path, lean, env)
    print(f"Kernel-checked {node.module} / [{node.start},{node.stop})", flush=True)
    if args.close_gap:
        close_gap(cut, node, path, lean, env)


if __name__ == "__main__":
    main()
