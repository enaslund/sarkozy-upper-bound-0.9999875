"""Compare the printed baseline middle tables, piece by piece, with their named providers."""

import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "research/push_2026_10_25/global"


def displayed_number(field):
    numeral = field.strip().strip("$")
    decimal, exponent = re.fullmatch(r"(\d+(?:\.\d+)?)(?:\\cdot10\^\{(-?\d+)\})?", numeral).groups()
    multiplier = F(10) ** int(exponent or 0)
    precision = len(decimal.partition(".")[2])
    return F(decimal) * multiplier, multiplier / (10 ** precision)


def upper(value):
    if isinstance(value, dict):
        for key in ("exact_hi", "upper", "hi"):
            if key in value:
                return F(value[key])
        raise ValueError(f"No upper endpoint in {value}")
    return F(value)


def piece_endpoint(field):
    """Read the three exact forms used for geometric endpoints in Appendix E."""
    value = field.strip("$")
    if value.isdecimal():
        return int(value)
    match = re.fullmatch(r"(?:(\d+)\\cdot)?2\^\{(\d+)\}", value)
    assert match, field
    return int(match[1] or 1) * 2 ** int(match[2])


def main():
    source = json.loads((DATA / "refined_L570_source.json").read_text())
    evidence = json.loads((DATA / "refined_L570_charges.json").read_text())
    portfolio, = evidence["portfolios"]
    sys.path.insert(0, str(ROOT / "research/advance_2026_10_24/local"))
    from low_domain import raw_ledgers
    raw = raw_ledgers(source, F(127, 500))["rows"]
    sys.path.insert(0, str(ROOT / "research/advance_2026_10_24/global"))
    from piece_data_beta import compute
    native = compute(source, evidence, variant="modular")["rows"]
    baseline = json.loads((DATA.parent / "artifacts/author.json").read_text())["result"]
    caps = baseline["restoration_product_caps"]["rows"]
    replacements = {r["X"]: r["after"] for r in baseline["new_root_restoration"]}
    appendix = (ROOT / "paper/sections/E_data.tex").read_text()
    tables = {}
    for block in appendix.split(r"\begin{longtable}")[1:]:
        body = block.split(r"\end{longtable}")[0]
        label = re.search(r"\\label\{([^}]+)\}", body)
        key = label[1] if label else "matching-prices"
        rows = [line.removesuffix(r"\\").split(" & ") for line in body.splitlines()
                if re.match(r"^\$\d+\$(?:\$\^\\ast\$)? &", line)]
        tables[key] = rows

    comparisons = 0
    def compare(key, i, start, expected, *, exact=(), lower=()):
        nonlocal comparisons
        rows = tables[key]
        assert len(rows) == 33 and rows[i][0].removesuffix(r"$^\ast$") == "$%d$" % (i + 1), (key, i)
        for j, datum in enumerate(expected, start):
            cell = rows[i][j]
            value, unit = displayed_number(cell)
            bound = upper(datum)
            correct = 0 <= value - bound <= unit
            if j in exact:
                correct = value == bound
            if j in lower:
                correct = 0 <= bound - value <= unit
            assert correct, (key, i+1, j, cell, bound)
            comparisons += 1

    pieces = zip(source["middle"]["pieces"], portfolio["bands"], raw, native, caps, strict=True)
    for i, (piece, band, row, inputs, cap) in enumerate(pieces):
        x = row["X"]
        assert int(piece["X"]) == int(band["X"]) == inputs["X"] == cap["X"] == x
        local = piece["local"]
        printed = tables["tab:record:middle-pieces"][i]
        for j, coord in ((1, "X"), (2, "Y")):
            assert piece_endpoint(printed[j]) == int(piece[coord]) == int(band[coord]), (i, coord)
        finite_blocks = sum(part["blocks"] for part in band["finite_parts"])
        assert printed[3] == (f"${finite_blocks}$" if finite_blocks else "--"), (i, "blocks")
        cells, sizes = "--", "--"
        for record in band["analytic"]:
            ns = sorted(int(n) for n in record["cardinalities"])
            cell_count = record["cells"]
            assert sum(record["cardinalities"].values()) == cell_count
            pair = (f"${cell_count}$", f"${ns[0]}$--${ns[-1]}$")
            assert cells == "--" or (cells, sizes) == pair, i
            cells, sizes = pair
        assert printed[4:6] == [cells, sizes], (i, "analytic cells")
        comparisons += 5
        compare("tab:record:middle-pieces", i, 6, piece["degree_charges"])
        compare("tab:record:middle-charges", i, 1, [band["charges"][k] for k in ("U0", "positive", "sharp", "variation")])
        compare("tab:data:middle-weights", i, 1, [local["weights"][k] for k in ("D", "R", "C", "vL", "vD", "vR", "vC")],
                exact=(1, 2, 4, 5, 6, 7))
        compare("tab:data:cut-caps", i, 1, [local["spectra"][k]["block_d"] for k in ("L20", "L21", "F21", "E21", "L10")])
        root = replacements.get(x, inputs)
        compare("tab:data:piece-values", i, 1, [inputs["count"], inputs["h"], root["M"], root["chi"],
                inputs["kf"], inputs["eps"], F(inputs["H"])-1, inputs["starts"], cap["log_cap"]],
                exact=(1,), lower=(8,))
        compare("tab:data:prices", i, 1, [row["bounds"][k] for k in ("F_leading_over_r", "F_remainder_over_q", "F_symmetric_over_q")]
                + [row["prices"][k] for k in ("BF", "LF", "RF", "SF")])
        compare("matching-prices", i, 1, [row["E_bounds"][k] for k in ("E_symmetric_over_r", "E_remainder_over_qr")]
                + [row["prices"][k] for k in ("LE", "GE", "RE", "SE", "other_s", "other_a")])
        m = row["matching"]
        weights = local["weights"]
        assert upper(weights["S"]) == upper(weights["D"]) and upper(weights["vS"]) == upper(weights["vD"])
        excess = [upper(weights["D"]) * upper(m[k]) - upper(weights["vD"]) for k in ("old_left", "old_right")]
        compare("tab:data:sides", i, 1, [m["count"], upper(m["density"])-1, m["absolute_new_coefficient"],
                m["old_left"], m["old_right"], m["left"], m["right"], *excess], exact=(1,))
    print(f"Checked {comparisons} printed entries across all 33 middle pieces.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
