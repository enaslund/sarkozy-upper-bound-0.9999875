#!/usr/bin/env python3
"""Generate resumable archive batches for the original physical nonstar prefix.

Each archive can be passed to compact_historical.py emit and checked by Lean.
The separate records in this directory describe generation and arithmetic
agreement with GMP. Kernel acceptance comes from the emitted Lean proofs.
"""
import argparse
import fcntl
from hashlib import sha256
import json
from pathlib import Path
import tempfile

import assemble_replay
import compact_historical
import lean_replay


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def save(path, contents):
    temp = path.with_suffix(path.suffix+".new")
    temp.write_bytes(contents)
    temp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cut", required=True, choices=lean_replay.COUNTS)
    parser.add_argument("--before-column", type=int, default=32)
    parser.add_argument("--roots-per-batch", type=int, default=16)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--start", type=int, default=0, help="first batch index")
    parser.add_argument("--stop", type=int, help="exclusive batch index")
    args = parser.parse_args()
    if not 1 <= args.before_column <= 36 or args.roots_per_batch < 1 or args.start < 0:
        parser.error("invalid column, batch size or start")
    path = args.output.resolve()
    path.mkdir(parents=True, exist_ok=True)
    roots, _ = assemble_replay.enumerate_roots(args.cut)
    assemble_replay.compare_reference(args.cut, roots)
    roots = [r for r in roots if r.key >> 31 < args.before_column]
    groups = [roots[i:i+args.roots_per_batch] for i in range(0, len(roots), args.roots_per_batch)]
    end = len(groups) if args.stop is None else args.stop
    if not args.start <= end <= len(groups):
        parser.error("batch range outside the selected prefix")
    selected = [lean_replay.DATA / f"{args.cut}_{f}.txt"
                for f in ("refine_graph", "refine_order", "refine_factors", "factors", "tail_classes")]
    sources = [Path(__file__), Path(lean_replay.__file__), Path(compact_historical.__file__),
               Path(assemble_replay.__file__), lean_replay.HERE/"generate_tree.cpp",
               lean_replay.HERE/"sum_coefficients.cpp", *selected]
    settings = dict(cut=args.cut, before_column=args.before_column, roots_per_batch=args.roots_per_batch,
                    inputs={s.name: digest(s) for s in sources},
                    root_order=sha256("\n".join(f"{r.identifier}/{r.key}/{r.mass}" for r in roots).encode()).hexdigest())
    manifest = path/"manifest.json"
    # The same cut can be generated concurrently in disjoint output directories.
    with (path/".lock").open("a") as lock, tempfile.TemporaryDirectory(prefix="sark-root-batch-") as tmp:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if manifest.exists() and json.loads(manifest.read_text()) != settings:
            parser.error("archive inputs differ from the existing manifest")
        if not manifest.exists() and any(p.name != ".lock" for p in path.iterdir()):
            parser.error("an uninitialized output directory must be empty")
        save(manifest, (json.dumps(settings, sort_keys=True)+"\n").encode())
        work = Path(tmp)
        bins = compact_historical.binaries(work)
        for idx in range(args.start, end):
            packet = path/f"batch-{idx:06d}.sroot.xz"
            receipt = packet.with_suffix(".json")
            group = groups[idx]
            ids = [r.identifier for r in group]
            if receipt.exists() and packet.exists() and json.loads(receipt.read_text())["sha256"] == digest(packet):
                continue
            rows, payload = compact_historical.checked_pack(args.cut, ids, work, bins)
            if [(r[0], r[1], r[2]) for r in rows] != [(r.identifier, r.key, r.mass) for r in group]:
                raise ValueError("generated physical headers or masses differ from the reference")
            record = dict(batch=idx, roots=len(rows), first=rows[0][1], last=rows[-1][1],
                          leaves=sum(row is not None for *_, body in rows for _, row in body),
                          bytes=len(payload), sha256=sha256(payload).hexdigest())
            save(packet, payload)
            save(receipt, (json.dumps(record, sort_keys=True)+"\n").encode())
            print(json.dumps(record, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
