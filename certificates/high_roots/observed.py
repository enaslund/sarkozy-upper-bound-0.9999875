"""Visible and hidden EL22 features for the merge and constant compressions."""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import ceil, comb, prod
import sys
import re

from physical import HERE, cut, r_of, E, iv, smaller, largest
from model import embed, positive_definite
from root_terms import collisions
from nonroot import bound as nonstar

# The six-query finite bands and twelve-query tail use the same chamber graphs and latent emissions.
sys.path.insert(0, str(HERE.parent / "tail_repairs"))
from tail_geometry import PATS, records, base


def spectral(d, b, k):
    n = len(d)
    gram = [[sum(x * y for x, y in zip(u, v)) for v in b] for u in b]
    real = [[(k * k if i == j else 0) - gram[i][j] for j in range(n)] for i in range(n)]
    for sign in (-1, 1):
        positive_definite(embed(real, [[sign * k * x for x in row] for row in d]))
    return gram


def visible_entry(i, j, density, r, q):
    # The feature is a singleton precisely when its tuple has size one.
    if len(i) == len(j) == 1:
        return r * (1 + iv(q)).sqrt() / (1 - q)
    if len(i) == 1:
        x = i[0]
        size = len(j)
        if x not in j:
            return ((size + 1) * r + (size - 1) * q) / (1 - q)
        if size == 2:
            return iv(2 * q) / (1 - q)
        return ((size - 2) * r + size * q) / (1 - q)
    delta = set(i) ^ set(j)
    common = len(set(i) & set(j))
    size = len(delta)
    assert size > 0
    bound = iv(0) if size == 1 else iv(q) if size == 2 else (size - 1) * r
    bound += (common + (len(i) - 1) * (len(j) - 1)) * q
    return (bound + r * smaller(*(density[t] for t in delta)).sqrt()) / (1 - q)


def latent_bindings(c):
    edges = {(c["rec"]["V"][i], c["rec"]["V"][j]) for i, j in c["rec"]["E"]}
    for perm in permutations(range(3)):
        assert {
            ((perm[a], b, z), (perm[u], v, w)) for (a, b, z), (u, v, w) in edges
        } == edges
    matched = set()
    for rec in records():
        state = rec["state"]
        if rec["layers"] != 2 or state not in ("LR", "RL", "LC", "CL"):
            continue
        vv = sorted(base(rec["kind"])[0])
        n = len(vv)
        vertex = [
            (*(v[::-1] if state[0] == "L" else v), layer)
            for layer in range(2)
            for v in vv
        ]
        assert n == 18 and {(vertex[i], vertex[j]) for i, j in rec["old"]} == edges
        pattern = rec["record"].strip("L")
        labels = PATS["C"] if pattern.startswith("C") else PATS[pattern]
        assert set(labels) == ({0} if "C" in state else {0, 1})
        matched.add(rec["record"])
    assert len(matched) == 16


def observed_caps(bits, full_record):
    p = 2**bits
    q = F(1, p)
    r = r_of(p)
    c = cut("EL22")
    n = c["n"]
    d = c["sig"]
    assert n == 18 and set(c["d0"]) == set(c["r"]) == {4}
    supports = sorted(
        {
            s
            for N in c["N"]
            for k in range(2, len(N) + 1)
            for s in combinations(sorted(N), k)
        }
    )
    assert len(supports) == 162
    b = [[prod(d[i][j] for i in ss) for ss in supports] for j in range(n)]
    assert all(
        b[j][a] == (-1) ** len(ss) * prod(d[j][i] for i in ss)
        for j in range(n)
        for a, ss in enumerate(supports)
    )
    spectral(d, b, F(6))
    v = [c["rec"]["V"][j] for j in c["rec"]["plus"]]
    density = [2**degree / (1 - E(degree, n, p)) - 1 for degree in c["d0"]]
    assert all(x.gt(0) for x in density)
    stars = (
        sum(
            sum(comb(degree, k) * (k - 1) for k in range(3, degree + 1))
            for degree in c["r"]
        )
        * r
    )
    raw = nonstar("EL22", p)
    _, col = collisions("EL22", p, None)
    epsz = 2 * (iv(sum(comb(d, 2) for d in c["r"])) * q + stars) + raw + col
    assert epsz.lt(F(1, 2))
    rz = 1 / (1 - epsz)
    rho = rz * (stars + raw + col)
    latent_bindings(c)
    results = {}
    pairs = 0
    for kind, kept, k in [("G", {0, 1}, F(2188902, 10**6)), ("C", {0}, F(0))]:
        observed = [i for i, vv in enumerate(v) if vv[0] in kept]
        visible = [t for t, ss in enumerate(supports) if set(ss) <= set(observed)]
        bb = [[b[i][j] for j in visible] for i in observed]
        dd = [[d[i][j] for j in observed] for i in observed]
        if kind == "G":
            assert len(observed) == 12 and len(visible) == 60
            assert spectral(dd, bb, k) == [
                [int(i == j) for j in range(12)] for i in range(12)
            ]
        else:
            assert len(observed) == len(visible) == 6 and not any(
                any(row) for row in dd + bb
            )
        features = [(i,) for i in observed] + [supports[t] for t in visible]
        rows = [iv(0) for _ in features]
        for i, j in combinations(range(len(features)), 2):
            a = visible_entry(features[i], features[j], density, r, q)
            rows[i] += a
            rows[j] += a
            pairs += 1
        gamma = 1 + largest(rows)
        hidden = sum(
            (q * density[i] / (1 - q) for i in range(n) if i not in observed), iv(0)
        )
        for ss in supports:
            diff = set(ss) - set(observed)
            if diff:
                hidden += q * smaller(*(density[i] for i in diff)) / (1 - q)
        lead = gamma * k + 6 * (2 * (gamma * hidden).sqrt() + hidden)
        centered = rz * (r * lead + raw + col)
        g = F(ceil(F(((centered + rho * rho) / r).hi) * 10**9), 10**9)
        assert (r * g).lt(1)
        results[kind] = dict(g=str(g), positive_B=full_record["positive_B"])
    assert pairs == 2622
    # Independent binding to the displayed statement of the proposition.
    paper = (HERE.parents[1] / "paper/sections/25_upper_reference.tex").read_text()
    displayed = re.findall(
        r"\$\(g_\{\\rm G\},g_\{\\rm C\}\)\s*=\s*\(([\d.]+),\\,([\d.]+)\).*?for \$p_0=2\^\{(47|48)\}\$",
        paper,
        re.S,
    )
    claimed = {int(b): (F(g), F(c)) for g, c, b in displayed}
    assert claimed[bits] == tuple(F(results[k]["g"]) for k in ("G", "C"))
    assert F(full_record["positive_B"]["hi"]) < F(
        "39236.89926" if bits == 47 else "39227.259341"
    )
    return results
