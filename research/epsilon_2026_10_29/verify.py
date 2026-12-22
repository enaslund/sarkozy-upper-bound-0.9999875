#!/usr/bin/env python3
"""Recompute both scalar assemblies for the cyclic six-query construction.

All generated witnesses are local to a single run. The other certificate
families have their own entry points in the root Makefile.
"""
import json
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def run(script, *args):
    path = (HERE / script).resolve()
    print(f"Running {path.relative_to(ROOT)}", flush=True)
    subprocess.run([sys.executable, "-B", path, *args], cwd=ROOT, check=True)


def verify(work):
    roots = work / "roots.json"
    author = work / "closing_author.json"
    base = work / "baseline_author.json"
    review = work / "closing_review.json"
    a, density, k = F(1814179, 2000000000), F(1014587, 1000000), 863660
    run("cross_weighted_roots.py", "--output", roots)
    run("check_cross_weighted.py", "--author", roots, "--output", work / "root_check.json")
    run("evaluate.py", "--root-rows", roots, "--a", str(a), "--K", str(k),
        "--density", str(density), "--output", author, "--author-output", base)
    run("check_closing.py", "--author", author, "--baseline-author", base, "--output", review)
    run("check_closing_inputs.py", "--author", author, "--review", review,
        "--middle", work / "baseline_review.json")
    run("write_paper_values.py", "--author", author, "--check")
    run("../../certificates/root_caps/closing.py")
    run("../reviews/2026_11_21/check_tables.py")
    run("check_analytic_domain.py", work / "domain.json")
    run("check_ss.py")
    run("check_lc_cl.py")
    run("check_dense_review.py", work / "dense.json")

    first, = json.loads(author.read_text())["results"]
    second = json.loads(review.read_text())
    assert second["status"] == "PASS_INDEPENDENT_COMPLETE_JOINT_CLOSING"
    assert second["gates"]["class_count"] == 192
    assert second["gates"]["even_word_count"] == 36
    saving = a / (72 - density)
    assert saving == F(1814179, 141970826000)
    for row in first, second:
        assert (F(row["a"]), F(row["density"]), row["K"]) == (a, density, k)
        assert F(row["epsilon"]) == saving
    lo = max(F(first["theta"]["lo"]), F(second["theta"]["lower"]))
    hi = min(F(first["theta"]["hi"]), F(second["theta"]["upper"]))
    assert lo <= hi < F(".999999771") and 1 - hi > F("2.29e-7")
    print(f"PASS. Both enclosures overlap. Saving {saving}, Theta < 0.999999771.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions before running the certificate checks.")
    # The original independent checker records paths relative to the repository.
    build = ROOT / "_build"
    build.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=build) as tmp:
        verify(Path(tmp))
