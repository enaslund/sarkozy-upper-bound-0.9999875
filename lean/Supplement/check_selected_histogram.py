"""Re-sieve the 35 selected parts and compare both integer weights to the Lean table.

The original exact_block_histogram.csv has SHA-256
2b85805d1fd33962e018766248ec0bfbd9c209524689ccf7b04c3a6b9302a667.
Budget 1 and native parts 2–36 give 10,099 rows. Combining starting bins
leaves 9,388 occupied part/bucket pairs. Use --native-subset to reconstruct
those CSV rows from the public data, including block counts and all three
native weights. With --original-csv PATH, also compare the reconstructed
bytes with the corresponding rows of the authenticated full CSV.
"""

import argparse
from ast import literal_eval
from bisect import bisect_right
from collections import defaultdict
from hashlib import sha256
from math import isqrt
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
NUMBERS = HERE.parent / "Sarkozy" / "PaperNumbers"
BUDGET = 570 * 2**40
NATIVE_CSV_SHA256 = "2b85805d1fd33962e018766248ec0bfbd9c209524689ccf7b04c3a6b9302a667"
SELECTED_CSV_SHA256 = "1b20d852926970945aa92634d734375a9ed15b87940e25ba067bc227f67ebad0"
NATIVE_HEADER = b"budget_id,part_id,first_bin,price_bucket,blocks,w2_2pow95,w3_2pow95,w4_2pow95\n"


def ceil_div(n, d):
    return (n + d - 1) // d


def list_literal(source, name):
    match = re.search(rf"^def {name} : List [^\n]+? := (\[[^\]]*\])", source, re.M)
    if match is None:
        raise ValueError(f"Missing Lean literal {name}")
    return literal_eval(match[1])


def read_chunks(source, prefix):
    names = re.findall(rf"^def ({prefix}[0-9]+) : List ", source, re.M)
    if names != [prefix + str(i) for i in range(len(names))]:
        raise ValueError(f"Unexpected ordering of {prefix} chunks")
    return [value for name in names for value in list_literal(source, name)]


def primes_three_mod_four(start, stop):
    limit = isqrt(stop - 1)
    small = bytearray(b"\x01") * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if small[p]:
            small[p * p :: p] = bytes((limit - p * p) // p + 1)
    base = [(p, pow(4, -1, p)) for p in range(3, limit + 1, 2) if small[p]]
    if limit >= start:
        raise ValueError("The selected range must be above its sieve primes")
    segment = 2**20
    unmarked = re.compile(b"\x01")
    for lo in range(start + (3 - start) % 4, stop, 4 * segment):
        n = min(segment, (stop - 1 - lo) // 4 + 1)
        flags = bytearray(b"\x01") * n
        for p, inverse in base:
            first = -lo * inverse % p
            if first < n:
                flags[first::p] = bytes((n - 1 - first) // p + 1)
        for hit in unmarked.finditer(flags):
            yield lo + 4 * hit.start()


def check_native_rows(rows, original_csv):
    data = bytearray(NATIVE_HEADER)
    for (part, first_bin, bucket), (count, w2, w3, w4) in sorted(rows.items()):
        data.extend(f"1,{part},{first_bin},{bucket},{count},{w2},{w3},{w4}\n".encode("ascii"))
    digest = sha256(data).hexdigest()
    if len(rows) != 10099 or digest != SELECTED_CSV_SHA256:
        raise ValueError(f"Native subset differs: {len(rows)} rows, SHA-256 {digest}")
    if original_csv is not None:
        original = original_csv.read_bytes()
        if sha256(original).hexdigest() != NATIVE_CSV_SHA256:
            raise ValueError("Full CSV differs from the published digest")
        header, *body = original.splitlines(keepends=True)
        selected = bytearray(header)
        for line in body:
            budget_id, part_id, _ = line.split(b",", 2)
            if budget_id == b"1" and 2 <= int(part_id) <= 36:
                selected.extend(line)
        if selected != data:
            raise ValueError("Reconstructed native subset differs from the authenticated CSV rows")
    return digest


def replay(native_subset=False, original_csv=None):
    bin_source = (NUMBERS / "BinData.lean").read_text()
    ends = read_chunks(bin_source, "binEnds")
    parts = [x for x, _, _ in list_literal(bin_source, "thresholdData")]
    weights = read_chunks((HERE / "SelectedHistogramLogsData.lean").read_text(), "weights")
    if (len(parts) != 36 or len(ends) != len(weights) or ends[-1] != parts[-1]
            or not all(a < b for a, b in zip(parts, parts[1:]))
            or not all(a < b for a, b in zip(ends, ends[1:]))):
        raise ValueError("Inconsistent partition or log table")

    ledger = (NUMBERS / "HistData.lean").read_text()
    expected = {}
    for k in range(len(parts) - 1):
        for bucket, w2, w3 in read_chunks(ledger, f"hist{k:02d}c"):
            key = (k, bucket)
            if key in expected:
                raise ValueError(f"Duplicate ledger entry {key}")
            expected[key] = (w2, w3)

    actual = defaultdict(lambda: (0, 0))
    native_rows = defaultdict(lambda: [0, 0, 0, 0]) if native_subset or original_csv is not None else None
    block_count = 0
    part = 0
    upper = bisect_right(ends, parts[0])
    head = head_bin = used = 0

    def close():
        nonlocal block_count, head, used
        if not head:
            return
        bucket = ceil_div(2**16 * used, BUDGET)
        w2 = ceil_div(2**95, head)
        w3 = ceil_div(2**127, head * isqrt(2**64 * head))
        total2, total3 = actual[part, bucket]
        actual[part, bucket] = (total2 + w2, total3 + w3)
        if native_rows is not None:
            # The original run starts two parts earlier and has 694 count
            # bins before the first public count bin at 2^24.
            row = native_rows[part + 2, head_bin + 694, bucket]
            row[0] += 1
            row[1] += w2
            row[2] += w3
            row[3] += ceil_div(2**95, head**2)
        block_count += 1
        head = used = 0

    for prime in primes_three_mod_four(parts[0], parts[-1]):
        while prime >= parts[part + 1]:
            close()
            part += 1
        while prime >= ends[upper]:
            upper += 1
        weight = weights[upper]
        if used + weight > BUDGET:
            close()
        if not head:
            head = prime
            head_bin = upper - 1
        used += weight
    close()
    if actual != expected:
        key = next(k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k))
        raise ValueError(f"Part/bucket {key}: computed {actual.get(key)}, recorded {expected.get(key)}")
    digest = check_native_rows(native_rows, original_csv) if native_rows is not None else None
    print(f"PASS: {len(parts)-1} parts, {block_count:,} blocks, {len(expected):,} occupied part/bucket pairs, both weights exact")
    if digest:
        print(f"PASS: {len(native_rows):,} native CSV rows, selected SHA-256 {digest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-subset", action="store_true", help="reconstruct the selected native CSV rows")
    parser.add_argument("--original-csv", type=Path, help="also compare with the full original CSV")
    options = parser.parse_args()
    replay(options.native_subset, options.original_csv)
