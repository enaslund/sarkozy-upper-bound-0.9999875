#!/usr/bin/env python3
"""Store a historical replay as compressed physical extraction records.

Pack a batch of original class IDs, then use emit to regenerate a normal
lean_replay.py module. Lean checks the resulting tokens and each profile.
The archive stores each distinct profile once. It reconstructs the 19-grid
integer tables from those profiles instead of storing per-fragment tables.
"""
import argparse
from collections import Counter
from io import BytesIO
import lzma
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import lean_replay


MAGIC = b"SARKROOT\x01"


def put_nat(out, n):
    if n < 0:
        raise ValueError("expected a natural number")
    while n >= 128:
        out.write(bytes([128 + (n % 128)]))
        n >>= 7
    out.write(bytes([n]))


def get_nat(src):
    result = 0
    shift = 0
    while True:
        b = src.read(1)
        if not b:
            raise ValueError("truncated integer")
        result |= (b[0] & 127) << shift
        if b[0] < 128:
            return result
        shift += 7


def leaf_bytes(k):
    if k not in (2, 3, 4):
        raise ValueError("invalid witness size")
    # Witness size, eight witness slots, two cover masks, two insertion orders.
    return (2 + 8*6 + 2*36 + 12*(36-k) + 7) // 8


def encode(cut, roots):
    src = BytesIO()
    src.write(MAGIC + bytes([int(cut[2:])]))
    frequencies = Counter(row for _, _, _, body in roots for _, row in body if row is not None)
    dictionary = [row for row, _ in frequencies.most_common()]
    position = {row: i for i, row in enumerate(dictionary)}
    put_nat(src, len(dictionary))
    for row in dictionary:
        for n in row:
            put_nat(src, n)
    put_nat(src, len(roots))
    for identifier, key, mass, body in roots:
        exponent = mass.bit_length()-1
        if mass <= 0 or (1 << exponent) != mass:
            raise ValueError("root mass is not a power of two")
        for n in (identifier, key, exponent, len(body)):
            put_nat(src, n)
        for token, row in body:
            if row is None:
                if token % 4 != 1:
                    raise ValueError("invalid split token")
                put_nat(src, 2*(token//4)+1)
            else:
                if token % 4 != 2 or (token//4) % 4 != row[0]-2:
                    raise ValueError("inconsistent witness size")
                put_nat(src, 2*position[row])
                src.write((token//4).to_bytes(leaf_bytes(row[0]), "little"))
    return lzma.compress(src.getvalue())


def decode(data):
    src = BytesIO(lzma.decompress(data))
    if src.read(len(MAGIC)) != MAGIC:
        raise ValueError("unrecognized historical archive")
    cut = {b"\x14": "LL20", b"\x16": "LL22"}[src.read(1)]
    dictionary = [tuple(get_nat(src) for _ in range(3)) for _ in range(get_nat(src))]
    roots = []
    for _ in range(get_nat(src)):
        identifier, key, exp, length = (get_nat(src) for _ in range(4))
        body = []
        for _ in range(length):
            field = get_nat(src)
            if field % 2:
                body.append((4*(field//2)+1, None))
            else:
                row = dictionary[field//2]
                width = leaf_bytes(row[0])
                encoded = src.read(width)
                if len(encoded) != width:
                    raise ValueError("truncated leaf")
                body.append((4*int.from_bytes(encoded, "little")+2, row))
        roots.append((identifier, key, 1 << exp, body))
    if src.read(1):
        raise ValueError("trailing archive data")
    return cut, roots


def tables(cut, roots):
    rows = [row for _, _, _, body in roots for _, row in body if row is not None]
    path = lean_replay.DATA / f"{cut}_factors.txt"
    bases = [list(map(int, line.split())) for line in path.read_text().splitlines()[2::2]]
    return lean_replay.segment_prices(rows, bases)


def binaries(work):
    result = []
    for name, libs in (("generate_tree", []), ("sum_coefficients", ["-lgmpxx", "-lgmp", "-lz"])):
        exe = work / name
        subprocess.run(["g++", "-O3", "-std=c++17", lean_replay.HERE / (name+".cpp"),
                        *libs, "-o", exe], check=True)
        result.append(exe)
    return result


def checked_pack(cut, ids, work, executables):
    roots, sums = lean_replay.regenerate(cut, ids, work, *executables)
    payload = encode(cut, roots)
    if decode(payload) != (cut, roots) or tables(cut, roots) != sums:
        raise ValueError("round trip disagrees with original records or GMP totals")
    return roots, payload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_subparsers(dest="mode", required=True)
    pack = mode.add_parser("pack", help="generate and pack the original physical class evidence")
    pack.add_argument("--cut", required=True, choices=lean_replay.COUNTS)
    pack.add_argument("--class-file", required=True, type=Path)
    pack.add_argument("--output", required=True, type=Path)
    emit = mode.add_parser("emit", help="restore a kernel-checkable Lean source module")
    emit.add_argument("archive", type=Path)
    emit.add_argument("--output", required=True, type=Path)
    emit.add_argument("--namespace", required=True)
    emit.add_argument("--segment-tokens", default=1024, type=int)
    args = parser.parse_args()
    if args.mode == "emit":
        if args.segment_tokens < 1 or not re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", args.namespace):
            parser.error("expected a positive segment length and a Lean identifier")
        cut, roots = decode(args.archive.read_bytes())
        src = lean_replay.module(cut, roots, tables(cut, roots), args.namespace, args.segment_tokens)
        args.output.write_text(src)
        return
    ids = list(map(int, args.class_file.read_text().split()))
    if not ids or len(ids) != len(set(ids)) or not all(0 <= i < lean_replay.COUNTS[args.cut] for i in ids):
        parser.error("expected a nonempty set of original physical class IDs")
    with TemporaryDirectory(prefix="compact-historical-") as tmp:
        work = Path(tmp)
        _, payload = checked_pack(args.cut, ids, work, binaries(work))
        args.output.write_bytes(payload)


if __name__ == "__main__":
    main()
