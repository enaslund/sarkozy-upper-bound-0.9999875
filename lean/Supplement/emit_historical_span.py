#!/usr/bin/env python3
"""Emit a kernel proof of all 24 historical grids from one compact archive.

Only the two integer tables and the proved span appear in the public interface.
The source is restored from all the original splits, ordered leaves and profile
signatures. The preceding batch's final key is supplied by --start-key.
"""
import argparse
from pathlib import Path
import re

import compact_historical
import lean_replay


def sources(path, namespace, start, limit, split):
    cut, roots = compact_historical.decode(path.read_bytes())
    if start < 0 or roots[0][1] < start:
        raise ValueError("start key exceeds first physical class key")
    short = cut[2:]
    low = compact_historical.tables(cut, roots)
    raw = lean_replay.module(cut, roots, low, namespace, limit)
    raw = raw.replace("module\n", "module\n\npublic import Supplement.SelectedUpperRootHistoricalSpan\n", 1)
    raw = raw.replace("@[expose] public section\n", "", 1)
    raw = raw.replace("def expected : List (List ℕ)", "@[expose] public def expected : List (List ℕ)", 1)
    end = f"end Sarkozy.Supplement.PartitionData.{namespace}"
    raw = raw[:raw.rindex(end)]
    data = lean_replay.HERE.parent / "high_roots" / "data" / f"{cut}_factors.txt"
    bases = [list(map(int, line.split())) for line in data.read_text().splitlines()[2::2]]
    rows = [row for _, _, _, body in roots for _, row in body if row is not None]
    high = lean_replay.segment_prices(rows, bases)
    projected = "stitched.replay" if "theorem stitched :" in raw else "profiles_checked"
    first, last = roots[0][1], roots[-1][1]+1
    mass = sum(r[2] for r in roots)
    files = {}
    high_proof = "private theorem priced : ∀ j i b, prices.amount j i b = highTable highRows j i b := by\n  decide +kernel"
    if split and projected == "stitched.replay":
        wire = [record for _, key, _, body in roots for record in [(4*key, None), *body]]
        parts = re.findall(r"^namespace (Fragment[0-9]+)\n(.*?)^end \1$", raw, flags=re.S | re.M)
        subtotals = [[0]*6 for _ in bases]
        previous = None
        names = []
        for idx, (fragment, code) in enumerate(parts):
            fragment_rows = [r for _, r in wire[idx*limit:(idx+1)*limit] if r is not None]
            amounts = lean_replay.segment_prices(fragment_rows, bases)
            for total, row in zip(subtotals, amounts, strict=True):
                for k, value in enumerate(row):
                    total[k] += value
            name = namespace + fragment
            imports = f"public import {previous}\n" if previous else ""
            files[name] = f"""module

public import Supplement.SelectedUpperRootHistoricalSpan
public import Supplement.PartitionDataSegment
{imports}
@[expose] public section
namespace Sarkozy.Supplement.PartitionData.{namespace}
open Sarkozy.F3Kernel Sarkozy.HistoricalSegments Sarkozy.Supplement.AnchorPrice
open Sarkozy.HistoricalHigh
set_option maxRecDepth {max(10000, limit+1000)}
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
set_option Elab.async false

namespace {fragment}
{code}
def highPart : List (List ℕ) := {lean_replay.table_literal(amounts)}

theorem high_prices : (highBases .ll{short}).map (fun a => projectedWeights a rows) = highPart := by
  decide +kernel

end {fragment}
{end}
"""
            previous = name
            names.append(fragment + ".high_prices")
        if subtotals != high or not previous:
            raise ValueError("high fragment prices do not add to the physical archive total")
        raw = re.sub(r"^namespace (Fragment[0-9]+)\n.*?^end \1$", "", raw, flags=re.M | re.S)
        raw = raw.replace("public import Supplement.SelectedUpperRootHistoricalSpan",
                          "public import Supplement.SelectedUpperRootHistoricalSpan\nimport " + previous, 1)
        high_proof = f"""private theorem high_projected :
    (highBases .ll{short}).map (fun a => projectedWeights a rows) = highRows := by
  simp only [rows,projectedTables_append,{", ".join(names)}]
  decide +kernel

private theorem priced (j : Fin 5) (i : Fin 3) (b : Bool) :
    prices.amount j i b = highTable highRows j i b :=
  high_at high_projected j i b"""
    files[namespace] = raw + f"""
open Sarkozy.HistoricalFull Sarkozy.HistoricalHigh Sarkozy.HistoricalAssembly

private noncomputable def physicalBlock : Block .ll{short} :=
  ofReplay _ {first} {last} {mass} tokens summary expected first_token accepted
    last_checked counts.2 weights_checked

private noncomputable def prices : Repricing physicalBlock :=
  Repricing.of_histogram _ rfl first_token (fun a => projectedWeights a rows)
    (fun a => replayWeights_projected {projected} a)

@[expose] public def highRows : List (List ℕ) := {lean_replay.table_literal(high)}

{high_proof}

public theorem checked_span : Span .ll{short} {start} {last} {mass} (rowTable expected) (highTable highRows) := by
  have h := Span.of_block physicalBlock prices {start} (by decide +kernel)
  have he : prices.amount = highTable highRows := funext fun j => funext fun i => funext fun b => priced j i b
  rw [he] at h
  exact h

{end}
"""
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--namespace", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--split-dir", type=Path, help="emit one module per checked fragment and a span module")
    parser.add_argument("--module-prefix", help="Lean namespace of the directory passed to --split-dir")
    parser.add_argument("--start-key", type=int, required=True)
    parser.add_argument("--segment-tokens", type=int, default=1024)
    args = parser.parse_args()
    if args.segment_tokens <= 0 or not re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", args.namespace):
        parser.error("expected a positive segment size and a Lean identifier")
    if args.module_prefix and (not args.split_dir or not re.fullmatch(
            r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", args.module_prefix)):
        parser.error("--module-prefix requires --split-dir and a dotted Lean module namespace")
    files = sources(args.archive, args.namespace, args.start_key, args.segment_tokens,
                    args.split_dir is not None)
    if args.split_dir:
        args.split_dir.mkdir(exist_ok=True, parents=True)
        for name, src in files.items():
            if args.module_prefix:
                src = re.sub(r"^(public import |import )([A-Za-z][A-Za-z0-9_]*)$",
                             lambda m: m[1] + args.module_prefix + "." + m[2] if m[2] in files else m[0],
                             src, flags=re.M)
            (args.split_dir / (name+".lean")).write_text(src)
    else:
        args.output.write_text(files[args.namespace])


if __name__ == "__main__":
    main()
