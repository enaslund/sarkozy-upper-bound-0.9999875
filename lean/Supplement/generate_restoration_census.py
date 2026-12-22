"""Rebuild the 33 rational witnesses for the quartic restoration sign count.

Only public Lean source tables are read. Logarithms of the geometric endpoints
are enclosed by the atanh series, with rational upper bounds for the tails.
Run with --check to verify the three Lean sources containing generated data.
"""

import argparse
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import ceil, factorial, floor, isqrt, prod
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "Sarkozy"
EXP_SCALE = 10**12
MASS_SCALE = 10**30
LOG_SCALE = 10**62
ANCHORS = (Q(5422587, 6103515625), Q(1814179, 2000000000))


@cache
def log_mantissa(x):
    z = (x - 1) / (x + 1)
    total = sum(2 * z ** (2*k + 1) / (2*k + 1) for k in range(100))
    return total, total + 2 * z**201 / (201 * (1 - z*z))


@cache
def log_integer(n):
    exponent = n.bit_length() - 1
    low, high = log_mantissa(Q(n, 2**exponent))
    two_low, two_high = log_mantissa(Q(2))
    return floor(LOG_SCALE * (low + exponent*two_low)), ceil(LOG_SCALE * (high + exponent*two_high))


def geometric_cap(start, stop, cells):
    low_start, high_start = log_integer(start)
    low_stop, high_stop = log_integer(stop)
    denominator = LOG_SCALE * cells
    bounds = []
    for j in range(1, cells + 1):
        low = (cells - j)*low_start + j*low_stop
        high = (cells - j)*high_start + j*high_stop
        n = 570 * denominator // high
        if n != 570 * denominator // low:
            raise ValueError(f"Unresolved cardinality at cell {j} of {cells}")
        bounds.append((n*low, n*high))
    low = Q(max(b[0] for b in bounds), denominator)
    high = Q(max(b[1] for b in bounds), denominator)
    cap = Q(ceil(high * 10**52), 10**52)
    if not cap - Q(1, 10**52) < low <= high <= cap:
        raise ValueError("Unresolved outward log-cap rounding")
    return cap


def histograms():
    source = (SRC / "PaperNumbers/BinData.lean").read_text()
    table = source.split("def thresholdData :")[1].split("]")[0]
    endpoints = [int(x) for x in re.findall(r"\((\d+), \d+, \d+\)", table)]
    source = (SRC / "PaperNumbers/HistData.lean").read_text()
    maxima = {}
    for piece, rows in re.findall(r"def hist(\d\d)c\d+ : [^\n]* := \[(.*?)\]", source, re.S):
        bins = [int(x) for x in re.findall(r"\((\d+), \d+, \d+\)", rows)]
        maxima[int(piece)] = max(maxima.get(int(piece), 0), *bins)
    if len(endpoints) != 36 or sorted(set(endpoints)) != endpoints or set(maxima) != set(range(35)):
        raise ValueError("Unexpected selected histogram layout")
    return endpoints, maxima


def exp_bounds(log_cap, anchor):
    # Range-reduce exp(2*a*L) at a*L. These are exactly the tests in ExpWitness.Valid.
    x = anchor * log_cap
    total = sum(x**k / factorial(k) for k in range(18))
    error = x**18 * 19 / (factorial(18) * 18)
    return floor(EXP_SCALE * (total-error)), ceil(EXP_SCALE * (total+error))


def rows():
    endpoints, maxima = histograms()
    cells = {int(i): int(n) for i, n in re.findall(
        r"def geo(\d+) : GeoQ :=\s*⟨(\d+),", (SRC / "AnalyticCells/CellData.lean").read_text())}
    if set(cells) != set(range(28, 33)) or sum(cells.values()) != 1950:
        raise ValueError("Unexpected geometric cell layout")
    for i in range(33):
        text = (SRC / f"MiddleRecords/CompletionData/Record{i:02}.lean").read_text()
        record = {k: Q(x.replace(" ", "")) for k, x in re.findall(
            r"^  (start|stop|[wv][A-Z]) := (\d+(?: / \d+)?)$", text, re.M)}
        start, stop = int(record["start"]), int(record["stop"])
        parts = [j for j in range(35) if start <= endpoints[j] < endpoints[j+1] <= stop]
        cap = max((Q(570 * maxima[j], 65536) for j in parts), default=Q(0))
        if i in cells:
            cap = max(cap, geometric_cap(max(start, endpoints[-1]), stop, cells[i]))
        if not 0 < cap <= 570:
            raise ValueError(f"Invalid assigned cap for piece {i}")
        t = Q(1, isqrt(start))
        h = ((5*record["wD"] + record["vL"])*t + (6*record["wR"] + 5*record["vD"])*t**2
             + (2*record["wC"] + 6*record["vR"])*t**3 + 2*record["vC"]*t**4)
        mass = MASS_SCALE + ceil(MASS_SCALE*h)
        base = exp_bounds(cap, ANCHORS[0])
        final = exp_bounds(cap, ANCHORS[1])
        yield (cap, mass, *base, *final)


def source():
    header = """module

public import Sarkozy.Certificates.Exponential

/-! Rational witnesses for the 33 assigned restoration caps.
Generated from the public histogram, cells and weights by
`generate_restoration_census.py`. -/

@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

structure Row where
  logCap : ℚ
  mass : ℕ
  baseLo : ℕ
  baseHi : ℕ
  finalLo : ℕ
  finalHi : ℕ
  deriving DecidableEq

def rows : Array Row := #[
"""
    lines = [header]
    for i, (cap, *fields) in enumerate(rows()):
        numbers = ", ".join(str(n) for n in fields)
        lines.append(f"  ⟨{cap.numerator}/{cap.denominator}, {numbers}⟩" + (",\n" if i < 32 else "\n"))
    return "".join(lines) + "]\n\ndef data (i : Fin 33) : Row := rows[i.val]'i.isLt\n\nend Sarkozy.RecordInduction.Selected.Restoration.Census\n"


def log_source():
    endpoints, _ = histograms()
    points = [endpoints[-1]]
    for i in range(28, 33):
        path = SRC / f"MiddleRecords/CompletionData/Record{i:02}.lean"
        points.append(int(re.search(r"^  stop := (\d+)$", path.read_text(), re.M)[1]))
    header = """module

public import Sarkozy.Certificates.Exponential

/-! Proposed 62-decimal logarithm intervals for the six public geometric
endpoints. All six are checked by exponentiating both ends in Lean. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

structure LogEdge where
  x : ℕ
  low : ℚ
  high : ℚ
  lowExpLo : ℕ
  lowExpHi : ℕ
  highExpLo : ℕ
  highExpHi : ℕ
  deriving DecidableEq

def logEdges : Array LogEdge := #[
"""
    lines = [header]
    precision = 10**80
    for i, n in enumerate(points):
        left, right = log_integer(n)
        values = []
        for edge in (left, right):
            q = Q(edge, 64 * LOG_SCALE)
            total = sum(q**k / factorial(k) for k in range(72))
            error = q**72 * 73 / (factorial(72) * 72)
            values.extend((floor(precision*(total-error)), ceil(precision*(total+error))))
        a, b, c, d = values
        if Q(b, precision)**64 > n or Q(c, precision)**64 < n:
            raise ValueError(f"Increase precision at endpoint {n}")
        fields = ", ".join(map(str, (a, b, c, d)))
        lines.append(f"  ⟨{n}, {left}/10^62, {right}/10^62, {fields}⟩" + (",\n" if i < 5 else "\n"))
    return "".join(lines) + "]\n\ndef edge (k : Fin 6) := logEdges[k.val]'k.isLt\n\nend Sarkozy.RecordInduction.Selected.Restoration.Census\n"


def proof_rows_source(template):
    """Regenerate the expected counts and the declarations splitting their kernel replay."""
    values = list(rows())
    piece_count = len(values)
    mass_denominator = MASS_SCALE**4
    exp_denominator = EXP_SCALE**8
    table = [[[0, 0] for _ in values] for _ in values]
    for q in combinations_with_replacement(range(piece_count), 4):
        mass = prod(values[i][1] for i in q)
        for anchor, offset in enumerate((2, 4)):
            lower = prod(values[i][offset]**2 for i in q)
            upper = prod(values[i][offset + 1]**2 for i in q)
            negative = lower * mass_denominator + exp_denominator * mass < lower * mass
            positive = upper * mass < upper * mass_denominator + exp_denominator * mass
            if negative == positive:
                raise ValueError(f"Ambiguous sign at anchor {anchor} for quartet {q}")
            table[q[0]][q[1]][anchor] += negative

    rows_start = "def negativeRows : Array (ℕ × ℕ) := #[\n"
    rows_end = "\n]\n\ndef expectedPair"
    before, rest = template.split(rows_start)
    _, after = rest.split(rows_end)
    counts = ",\n".join("  " + ", ".join(f"({base},{final})" for base, final in row) for row in table)
    template = before + rows_start + counts + rows_end + after

    proofs = []
    for a in range(piece_count):
        for b in range(a, piece_count):
            proofs.append(f"check_pair test{a:02}_{b:02} {a} {b}")
        proofs.extend(("", f"private theorem first{a:02} (b : Fin 33) (h : {a} ≤ b) : PairChecked {a} b := by", "  fin_cases b"))
        for b in range(piece_count):
            proof = (f"False.elim ((by decide : ¬ ({a} : Fin 33) ≤ {b}) h)"
                     if b < a else f"test{a:02}_{b:02}")
            proofs.append(f"  · exact {proof}")
        proofs.append("")
    proofs.extend(("private theorem pair_checked (a b : Fin 33) (h : a ≤ b) : PairChecked a b := by", "  fin_cases a"))
    proofs.extend(f"  · exact first{a:02} b h" for a in range(piece_count))

    start = template.index("\ncheck_pair test") + 1
    stop = template.index("\nprivate theorem row_checked", start)
    return template[:start] + "\n".join(proofs) + "\n" + template[stop:]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for filename, generated in (("SelectedRestorationCensusData.lean", source()),
                                ("SelectedRestorationCensusLogs.lean", log_source()),
                                ("SelectedRestorationCensusRows.lean",
                                 proof_rows_source((HERE / "SelectedRestorationCensusRows.lean").read_text()))):
        path = HERE / filename
        if args.check:
            if path.read_text() != generated:
                raise SystemExit(f"Stale witnesses in {path}")
        else:
            path.write_text(generated)
    if args.check:
        print("Reproduced 33 restoration witnesses, six logarithm enclosures and 561 pairs of sign counts.")
