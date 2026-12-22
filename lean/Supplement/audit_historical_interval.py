#!/usr/bin/env python3
"""Check the original middle span against each integer target in Certificate 27.9.

Read complete batch receipts from evaluate_historical.py. Replay the boundary
classes directly from the archived trees wherever the two span boundaries split
a batch. Report SHA-256 digests of the canonically serialized 24 × 6 tables.
"""
import argparse
from bisect import bisect_left
from hashlib import sha256
import json
from pathlib import Path
import re
import tempfile

import evaluate_historical as replay


def grid_sum(grids):
    total = [[0] * 6 for _ in range(24)]
    for grid in grids:
        for target, row in zip(total, grid, strict=True):
            for column, value in enumerate(row):
                target[column] += value
    return total


def kernel_grid(path, declaration, rows):
    source = path.read_text()
    match = re.search(r'\bdef ' + re.escape(declaration) + r'\s*:\s*List \(List ℕ\)\s*:=\s*', source)
    if not match:
        raise ValueError(f"missing grid {declaration} in {path}")
    grid, _ = json.JSONDecoder().raw_decode(source[match.end():])
    if len(grid) != rows or any(len(row) != 6 or any(type(n) is not int or n < 0 for n in row)
                                for row in grid):
        raise ValueError(f"invalid grid {declaration} in {path}")
    return grid


def kernel_margins(cut):
    here = replay.HERE
    number = cut[2:]
    head_files = (here / f"SelectedUpperRootHistoricalHeadData{number}.lean",
                  here / "HistoricalHead" / f"{cut}NextSixteen.lean")
    head = grid_sum(kernel_grid(p, "expected", 19) + kernel_grid(p, "highRows", 5) for p in head_files)
    # ColumnData covers the last three columns. The FourCols parts cover the fourth.
    parts = sorted((here / "HistoricalFull").glob(f"FourCols{number}Part*.lean"))
    if not parts:
        raise ValueError("no fourth-column subtrees")
    low_parts = [kernel_grid(p, "expected", 19) for p in [*parts, here / f"ColumnData{number}.lean"]]
    low = [[sum(column) for column in zip(*rows, strict=True)] for rows in zip(*low_parts, strict=True)]
    high = kernel_grid(here / f"SelectedUpperRootHistoricalQuote{number}.lean", f"suffixTable{number}", 5)
    return head, low + high


def grid_hash(grid):
    return sha256(json.dumps(grid, separators=(",", ":")).encode()).hexdigest()


def audit(cut, receipt_dir, executable, work):
    manifest = json.loads((receipt_dir / "inputs.json").read_text())
    roots, mass = replay.assemble_replay.enumerate_roots(cut)
    size = manifest["classes_per_batch"]
    if type(size) is not int or size < 1:
        raise ValueError("invalid classes per batch")
    if replay.provenance(cut, size, roots, executable) != manifest:
        raise ValueError("receipt provenance differs from the current sources, engine or physical root order")
    reference, leaves = replay.published(cut)
    head_grid, suffix_grid = kernel_margins(cut)
    head = bisect_left(roots, {"LL20": 50855937, "LL22": 50880513}[cut], key=lambda r: r.key)
    edge = bisect_left(roots, (64 * 32) * 2**25, key=lambda r: r.key)
    if head != 96 or roots[edge - 1].key + 1 != 67705372674:
        raise ValueError("unexpected original archive boundaries")
    tools = replay.compact_historical.binaries(work)
    runner = [str(executable)] if executable else ["lake", "env", "lean", "--run", str(replay.DRIVER)]

    split_batches = {}

    def interval(start, stop):
        """Consume whole original batches and regenerate both incomplete ends."""
        grids = []
        census = 0
        for batch in range(start // size, (stop - 1) // size + 1):
            low, high = batch * size, min((batch + 1) * size, len(roots))
            left, right = max(start, low), min(stop, high)
            lo = roots[left - 1].key + 1 if left else 0
            if (left, right) == (low, high):
                rec = json.loads((receipt_dir / f"batch-{batch:06d}.json").read_text())
                if rec["cut"] != cut:
                    raise ValueError("receipt belongs to another cut")
                replay.validate(rec, roots[left:right], lo)
            else:
                split = work / f"{left}-{right}"
                split.mkdir()
                _, rec = replay.evaluate((0, roots[left:right], lo, cut, split, tools, runner))
                split_batches.setdefault(batch, []).append(rec)
            grids.append(rec["prices"])
            census += rec["leaves"]
        return grid_sum(grids), census

    prefix, n1 = interval(0, head)
    middle, n2 = interval(head, edge)
    suffix, n3 = interval(edge, len(roots))
    for batch, parts in split_batches.items():
        left, right = batch * size, min((batch + 1) * size, len(roots))
        rec = json.loads((receipt_dir / f"batch-{batch:06d}.json").read_text())
        replay.validate(rec, roots[left:right], roots[left - 1].key + 1 if left else 0)
        if (rec["cut"] != cut or sum(p["leaves"] for p in parts) != rec["leaves"]
                or grid_sum(p["prices"] for p in parts) != rec["prices"]):
            raise ValueError(f"freshly split batch {batch} differs from its receipt")
    if prefix != head_grid or suffix != suffix_grid:
        raise ValueError("boundary prices differ from the kernel-checked tables")
    if grid_sum([prefix, middle, suffix]) != reference or n1 + n2 + n3 != leaves:
        raise ValueError("the three intervals do not reproduce the full published grid and leaf count")
    ranges = [(0, head, n1, prefix), (head, edge, n2, middle), (edge, len(roots), n3, suffix)]
    result = []
    for start, stop, count, grid in ranges:
        result.append(dict(first_class=start, stop_class=stop, lo=roots[start-1].key+1 if start else 0,
                           hi=roots[stop-1].key+1, mass=sum(r.mass for r in roots[start:stop]),
                           leaves=count, prices_sha256=grid_hash(grid)))
    return dict(cut=cut, engine=manifest["engine"], executable_sha256=manifest["executable_sha256"],
                classes=len(roots), leaves=leaves, mass=mass, prices_sha256=grid_hash(reference),
                prefix=result[0], middle=result[1], suffix=result[2])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cut", required=True, choices=replay.lean_replay.COUNTS)
    parser.add_argument("--receipts", required=True, type=Path, help="completed evaluate_historical.py output")
    parser.add_argument("--executable", type=Path, default=replay.LEAN / ".lake/build/bin/historicalProfiles",
                        help="the native binary recorded in the receipts")
    args = parser.parse_args()
    manifest = json.loads((args.receipts / "inputs.json").read_text())
    executable = args.executable.resolve() if manifest["engine"] == "native" else None
    with tempfile.TemporaryDirectory() as directory:
        result = audit(args.cut, args.receipts, executable, Path(directory))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
