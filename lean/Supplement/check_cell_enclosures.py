"""Reconstruct the 123 geometric segment witnesses from the selected grid and anchor."""

from ast import literal_eval
from decimal import Decimal, ROUND_CEILING, localcontext
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def segment_witnesses(x, y, n, anchor):
    left, right = Decimal(x).ln(), Decimal(y).ln()
    width = (right - left) / n
    epsilon = Decimal(2411) / (5000000 * left)
    z = width / 2
    fade = (-z).exp()
    fraction = (1 - (1 + z) * fade) / z
    previous = Decimal(0)
    terms = []
    for j in range(n):
        u, v = left + j * width, left + (j + 1) * width
        cardinality = int(570 / v)
        price = (2 * anchor * cardinality * v).exp()
        g = price / cardinality
        jump = max(0, g - previous)
        previous = g
        ratio = width / v
        integral2 = sum(ratio**k / k for k in range(1, 21)) + 2 * ratio**21
        integral3 = 2 * ((1 - fade - fraction) / u + fraction / v)
        restart = price * (-u).exp()
        multiplier = (Decimal("0.5") + epsilon) * g
        edge = 2 * epsilon * jump / u
        terms.append((restart + multiplier * integral2 + edge,
                      (-u / 2).exp() * (restart + multiplier * integral3 + edge)))

    for start in range(0, n, 16):
        segment = terms[start:start + 16]
        yield (start, len(segment),
               *(int((sum(column) * 10**72).to_integral_value(rounding=ROUND_CEILING))
                 for column in zip(*segment)))


def main():
    plan = (HERE / "SelectedCellPlan.lean").read_text()
    grid_text = plan.split("def grid :", 1)[1].split("def low ", 1)[0]
    grids = re.findall(r"⟨(\d+), (\d+), (\d+), (\d+), (\d+)⟩", grid_text)
    data = (HERE / "SelectedStageData.lean").read_text()
    match = re.search(r"^def anchor : ℚ := (\d+) / 10\^(\d+)$", data, re.M)
    if len(grids) != 5 or match is None:
        raise ValueError("Cannot read the five published grids and rational anchor")
    cells = segments = 0
    with localcontext() as ctx:
        ctx.prec = 145
        anchor = Decimal(match[1]) / 10**int(match[2])
        for k, row in enumerate(grids):
            x, y, n, log_x, log_y = map(int, row)
            if (int(Decimal(x).ln() * 10**78), int(Decimal(y).ln() * 10**78)) != (log_x, log_y):
                raise ValueError(f"Grid {k} logarithm witnesses differ")
            source = (HERE / f"SelectedCellCheck{k}.lean").read_text()
            table = re.search(rf"^def rows{k} : List [^\n]+ :=\s*(\[[^\]]*\])", source, re.M)
            if table is None:
                raise ValueError(f"Cannot read the segment table for grid {k}")
            recorded = literal_eval(table[1])
            expected = list(segment_witnesses(x, y, n, anchor))
            if recorded != expected:
                raise ValueError(f"Grid {k} segment witnesses differ")
            cells += n
            segments += len(expected)
    print(f"PASS: all {cells:,} cells and both integer caps on {segments} segments reproduced")


if __name__ == "__main__":
    main()
