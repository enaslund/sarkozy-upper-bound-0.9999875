"""Recompute Table 13 from the other channel subtotals and the common finite upper assignments."""
from fractions import Fraction as F
import json
from math import comb, factorial, isqrt
from pathlib import Path
import re

from interval import Iv, iv

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1] / "paper"


def cosh(x):
    return (x.exp() + (-x).exp()) / 2


def eta_zeta(n, low, high):
    """Evaluate the two multiaffine coefficient minima at all vertices."""
    numer = [(1 + low)**k * (1 + high)**(n-k) for k in range(n+1)]
    zeta = min(v/(k*low + (n-k)*high) for k, v in enumerate(numer))
    if n == 1:
        return None, zeta
    eta = min((v-1)/(comb(k, 2)*low**2 + k*(n-k)*low*high + comb(n-k, 2)*high**2)
              for k, v in enumerate(numer))
    return eta, zeta


def check_closing():
    data = json.loads((HERE / "data/closing_inputs.json").read_text())
    vals = {key: Iv(iv(F(lo)).lo, iv(F(hi)).hi) for key, (lo, hi) in data.items()}
    theory = (PAPER / "sections/32_four_routes_closing.tex").read_text()
    match = re.search(r"S_u=([0-9.]+),\\qquad A_u=([0-9.]+)", theory)
    su, au = (iv(F(t.rstrip("."))) for t in match.groups())
    options = (PAPER / "four_routes_values.tex").read_text()
    frac = r"\\frac\{(\d+)\}\{(\d+)\}"
    density = F(*map(int, re.search(r"\\FourRoutesDensity\}\{" + frac, options).groups()))
    block = int(re.search(r"\\FourRoutesK\}\{(\d+)\}", options)[1])
    x, u, v = (vals[k] for k in ("x", "U", "V"))
    assert x.gt(0) and v.gt(0) and (u-v).gt(0)
    low, high = 1/F("2.004317"), F(1, 2)
    ratio = 1 + low
    eta0, zeta0 = F(211, 80), F(9, 4)
    y = F(".3842")*x
    Q = 19951586
    w = u/(1 + F(3, isqrt(Q))/(1-F(3, Q)))
    unit = u.exp()
    em = eta0*unit
    oz = zeta0*unit
    kr = unit
    for j in range(9):
        em += (eta_zeta(j+2, low, high)[0]-eta0)*v**j/factorial(j)
        oz += (eta_zeta(j+1, low, high)[1]-zeta0)*v**j/factorial(j)
    for j in range(1, 11):
        kr += (ratio**j-1)*v**j/factorial(j)
    alpha = x*x*(w.exp()-1-w)/(16*F("1.000003310")**2*w*w)
    matching = x*x*em/128
    odd = x*(y+y**3/6+y**5/120)*oz/64
    even = (y**2/2+y**4/24+y**6/720)*kr/64
    ce, co = su.exp()*cosh(au)-1, su.exp()*au.sinh()
    gross = (ce*(cosh(y)*kr+x*y.sinh()*oz) + co*(y.sinh()*kr+x*cosh(y)*oz))/64
    upper_error = vals["mean_error"]*((su+au).exp()-1)/64
    s, a, t = vals["S_other"]+su, vals["A_other"]+au, vals["T_other"]+su+au
    b, d, ri = (vals[k] for k in ("B", "D", "RI"))
    energy = b*(s.exp()*cosh(a)-1)-d
    jcost = b*t.exp()*(ri/2)**6
    wrap = b*(s+a).exp()*((1+(ri/2)*iv(block).rpow(-1+density/36))**6-1)
    m1 = 1+vals["native"]-vals["mean_error"]
    theta = F(63, 64)*(vals["L"]+energy) + jcost + wrap + (1-m1)/64
    theta += upper_error-alpha-matching-odd-even-gross
    rows = {"B": b, "L_0": vals["L"], "S": s, "A": a, "T": t, "D": d, r"\mathcal E": energy,
            "m_1": m1, "R_I": ri, "J": jcost, "W": wrap, r"D_{\rm var}": vals["variance"],
            r"\Delta_\alpha": alpha, r"\Delta_M": matching, r"\Delta_O": odd,
            r"\Delta_K": even, r"\Delta_u": gross, r"\mathcal R_u": upper_error}
    table = (PAPER / "four_routes_ledger.tex").read_text()
    printed = re.findall(r"\$([^$]+)\$ & \$([<>])([0-9.]+)\$", table)
    assert len(printed) == len(rows) and {key for key, _, _ in printed} == rows.keys()
    for key, sense, bound in printed:
        assert (rows[key].lt(F(bound)) if sense == "<" else rows[key].gt(F(bound))), key
    digits = re.search(r"outward enclosures with value\s+\$([0-9.]+)\\ldots", theory)[1]
    assert theta.gt(F(digits)) and theta.lt(F(digits) + F(1, 10**len(digits.split(".")[1])))
    assert theta.lt(F(".999999771"))
    print("Reconstructed all 18 entries of Table 13 and the joint closing from 13 upstream inputs:",
          theta.json(28), flush=True)
    return theta


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_closing()
