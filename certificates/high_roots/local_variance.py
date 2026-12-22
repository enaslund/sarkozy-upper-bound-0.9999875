"""Complete the internal neighborhood, including the H2 and weighted Gram bounds."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb
from physical import (
    largest,
    smaller,
    cut,
    r_of,
    Iv,
    E,
    e_minus,
    e_plus,
    deviation_ratios,
    consistent,
)


def positive_schur(matrix, weights=None):
    # Floating point only proposes positive weights. Every quotient is certified by interval arithmetic.
    if weights is None:
        floating = [[float(x.hi) for x in row] for row in matrix]
        v = [1.0] * len(matrix)
        for _ in range(150):
            w = [sum(a * b for a, b in zip(row, v)) for row in floating]
            scale = max(w)
            if not scale:
                break
            v = [x / scale for x in w]
        weights = [F(max(1, round(x * 10**9)), 10**9) for x in v]
    assert len(weights) == len(matrix) and min(weights) > 0
    return largest(
        (
            sum((z * w for z, w in zip(row, weights)), Iv.of(0)) / weights[k]
            for k, row in enumerate(matrix)
        ),
    ), weights


def prod(xs):
    out = Iv.of(1)
    for x in xs:
        out *= x
    return out


@lru_cache(None)
def geometry(name, k):
    c = cut(name)
    S = set(c["adj"][k])
    edges = [(u, v) for u, v in combinations(sorted(S), 2) if v in c["adj"][u]]
    color = {}
    for root in sorted(S):
        if root in color:
            continue
        color[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v in c["adj"][u] & S:
                if v not in color:
                    color[v] = 1 - color[u]
                    stack.append(v)
                assert color[v] != color[u]
    used = {v for e in edges for v in e}
    parent = {u: u for u in S}

    def find(u):
        while parent[u] != u:
            u = parent[u]
        return u

    forest = True
    for u, v in edges:
        a, b = find(u), find(v)
        if a == b:
            forest = False
        else:
            parent[a] = b
    square = not forest
    assert forest or (
        len(edges) == 4
        and len(used) == 4
        and all(len(c["adj"][u] & S) == 2 for u in used)
    )
    rows = []
    for mask in range(1, 1 << len(edges)):
        H = [e for j, e in enumerate(edges) if mask >> j & 1]
        choices = []
        for sub in range(1, 1 << len(H)):
            E = [e for j, e in enumerate(H) if sub >> j & 1]
            vs = [v for e in E for v in e]
            if len(vs) != len(set(vs)):
                continue
            # Forest cores have only singleton SCCs. The sole cyclic case is K22.
            mult = 2 if square and len(H) == 4 and len(E) == 2 else 1
            choices.append((len(E), mult, tuple(sorted(vs))))
        rows.append((mask, choices))
    return dict(S=sorted(S), edges=edges, color=color, forest=forest, rows=rows)


def base_diagonal(name, p, k):
    c = cut(name)
    n = c["n"]
    r = r_of(p)
    r2 = 1 / Iv.of(p)
    g = geometry(name, k)
    S = set(g["S"])
    edges = g["edges"]
    N = 2 * n
    pinned = {i: c["dtot"][i] - 1 - len(c["adj"][i] & S) for i in S}
    cross = c["r"][k]
    et = e_minus(cross, n, r)
    assert et.lt(1)
    kt = 2**cross / (1 - et)
    amin = {}
    aplus = {}
    bplus = {}
    kap = {}
    li = {}
    for i, m in pinned.items():
        em = e_minus(m, N, r)
        em1 = e_minus(m + 1, N, r)
        assert em.lt(1) and em1.lt(1)
        amin[i] = 1 - em
        aplus[i] = 1 + e_plus(m, p)
        bplus[i] = 1 + e_plus(m + 1, p)
        kap[i] = 2 ** (m + 1) / (1 - em1)
        li[i] = (kt * 2**m * aplus[i]).sqrt() * r + 2**m * r2
    linear = sum((li[i] * prod(bplus[j] for j in S - {i}) for i in S), Iv.of(0))
    pair = Iv.of(0)
    chosen = []
    for mask, choices in g["rows"]:
        candidates = []
        for size, mult, vs in choices:
            vset = set(vs)
            z = (
                mult
                * r**size
                * prod((2 ** (pinned[i] + 1) * bplus[i]).sqrt() for i in vset)
                * prod(bplus[i] for i in S - vset)
            )
            candidates.append(z)
        z = smaller(*candidates)
        pair += z
        chosen.append((mask, z))
    collision = (
        2 ** len(edges)
        * prod(bplus.values())
        * sum(
            (smaller(kap[u], kap[v]) for u, v in combinations(sorted(S), 2)),
            Iv.of(0),
        )
        * r2
    )
    excluded = prod(aplus.values()) * ((n - 1 - len(S)) * kt).sqrt() * r
    error = linear + pair + collision + excluded
    lower = prod(amin.values()) - error
    assert lower.gt(0), (name, p, k, float(error.hi), float(prod(amin.values()).lo))
    variance = (error / lower) ** 2
    ek = E(cross, n, p)
    assert ek.lt(1)
    diagonal = n * 2 ** (2 * cross) * r2 + 2**cross / (1 - ek) * (variance + ek * ek)
    return dict(
        diagonal=diagonal,
        relative_variance=variance,
        error=error,
        mean_lower=lower,
        linear=linear,
        pair=pair,
        collision=collision,
        excluded=excluded,
        neighbourhood=sorted(S),
        neighbourhood_edges=edges,
        pinned_degrees=pinned,
        cross_degree=cross,
        forbidden_bound=N,
        matching_choices=chosen,
    )


def refine(name, p, old):
    fresh = [diagonal_bound(name, p, k) for k in range(cut(name)["n"])]
    size = smaller(sum((q["diagonal"] for q in fresh), Iv.of(0)), old["Ehat2"])
    cond = {}
    epsH = {}
    remainder = {}
    eta = {}
    pp = Iv.of(p) / Iv.of(p - 1)
    for mod in (1, 3):
        mt = old["mats"][mod]
        cond[mod] = conditional_gram_error(name, p, mod, fresh, old)
        epsH[mod] = cond[mod]["bound"]
        remainder[mod] = 2 * (size * (mt["lH"] + epsH[mod])).sqrt() + size
        par = old["zeta"] * mt["lHn"] if mt["iota"] else Iv.of(0)
        extra = old["eps_neq"] + remainder[mod] + par
        eta[mod] = (
            (old["Rplus"] * pp - 1) * mt["lHplus"]
            + old["Rplus"] * pp * (epsH[mod] + extra)
            + old["epsV"] * mt["nDE"] ** 2
            + 2 * mt["nDE"] * old["etaQ"][mod]
        )
    return dict(
        old,
        Ehat2=size,
        epsH=epsH,
        eps_rem=remainder,
        etaB=eta,
        neighborhood_variance=fresh,
        conditional_gram=cond,
    )


def coeff(m, n):
    if not m or not n:
        return (0, 0, 0)
    if m == n == 1:
        return (1, 0, 0)

    def one(a, b):
        assert a >= 2
        h = a if a % 2 == 0 else a - 1
        return (
            h * (a + b - 1),
            a * (a - 2) + (max(b - 1, 0) if a % 2 else 0),
            a * (2 if a % 2 else 1),
        )

    return min(
        [one(m, n)] if n < 2 else [one(n, m)] if m < 2 else [one(m, n), one(n, m)]
    )


@lru_cache(None)
def profile(du, dv, fu, fv):
    out = [0, 0, 0]
    for k in range(du + 1):
        for l in range(dv + 1):
            z = coeff(k + fu, l + fv)
            w = comb(du, k) * comb(dv, l)
            for j in range(3):
                out[j] += w * z[j]
    return tuple(out)


def diagonal_bound(name, p, k):
    old = base_diagonal(name, p, k)
    c = cut(name)
    n = c["n"]
    r = r_of(p)
    r2 = 1 / Iv.of(p)
    S = set(old["neighbourhood"])
    pin = old["pinned_degrees"]
    g = geometry(name, k)
    b = {i: 1 + e_plus(pin[i] + 1, p) for i in S}
    amin = {i: 1 - e_minus(pin[i], 2 * n, r) for i in S}
    pair = Iv.of(0)
    for mask, matched in old["matching_choices"]:
        H = [e for j, e in enumerate(g["edges"]) if mask >> j & 1]
        candidates = [matched]
        for u, v in H:
            du, dv = pin[u] + 1, pin[v] + 1
            fu = sum(u in e for e in H) - 1
            fv = sum(v in e for e in H) - 1
            z = profile(du, dv, fu, fv)
            complete = r2 * (z[0] + r * z[1] + r2 * z[2])
            su = b[u] + du * 2**du * r2
            sv = b[v] + dv * 2**dv * r2
            exclusion = 2 * n * r2 * (2**du * sv + 2**dv * su)
            value = (complete + exclusion) * prod(b[i] for i in S - {u, v})
            candidates.append(value)
        pair += smaller(*candidates)
    error = old["linear"] + pair + old["collision"] + old["excluded"]
    lower = prod(amin.values()) - error
    assert lower.gt(0)
    variance = (error / lower) ** 2
    cross = old["cross_degree"]
    ek = E(cross, n, p)
    diagonal = n * 2 ** (2 * cross) * r2 + 2**cross / (1 - ek) * (variance + ek * ek)
    assert diagonal.hi <= old["diagonal"].hi
    return dict(
        old,
        pair=pair,
        error=error,
        mean_lower=lower,
        relative_variance=variance,
        diagonal=diagonal,
        previous_pair=old["pair"],
    )


def conditional_gram_error(name, p, mod4, fresh, old, weights=None):
    """Psi=psi_allowed+D; bound D by its conditional completion variances."""
    c = cut(name)
    n = c["n"]
    eh = [E(q, n, p) for q in c["r"]]
    dev = deviation_ratios(name, p)
    variance = [
        smaller(
            fresh[k]["relative_variance"],
            dev[k] * dev[k] / (4 * (1 + dev[k])),
        )
        for k in range(n)
    ]
    diagonal = [2 ** c["r"][k] * variance[k] / (1 - eh[k]) for k in range(n)]
    ymatrix = []
    hmatrix = []
    for k in range(n):
        row = []
        hrow = []
        for l in range(n):
            if k == l:
                hentry = 2 ** c["r"][k] * eh[k] / (1 - eh[k])
                yentry = diagonal[k]
            elif consistent(c, k, l, mod4):
                u = len(c["N"][k] | c["N"][l])
                common = len(c["N"][k] & c["N"][l])
                eu = E(u, n, p)
                hi = (1 + eu) / ((1 - eh[k]) * (1 - eh[l])) - 1
                lo = 1 - (1 - eu) / ((1 + eh[k]) * (1 + eh[l]))
                hentry = 2**common * largest((hi, lo))
                overlap = 2**common * (1 + eu) / ((1 - eh[k]) * (1 - eh[l]))
                yentry = smaller(
                    (diagonal[k] * diagonal[l]).sqrt(),
                    overlap * dev[k] * dev[l],
                )
            else:
                hentry = yentry = Iv.of(0)
            hrow.append(hentry)
            row.append(yentry)
        hmatrix.append(hrow)
        ymatrix.append(row)
    h0, hw = positive_schur(hmatrix, None if weights is None else weights["allowed"])
    ynorm, yw = positive_schur(
        ymatrix, None if weights is None else weights["deviation"]
    )
    ynorm = smaller(ynorm, sum(diagonal, Iv.of(0)))
    new = h0 + 2 * (ynorm * (old["mats"][mod4]["lH"] + h0)).sqrt() + ynorm
    return dict(
        bound=smaller(new, old["epsH"][mod4]),
        new_bound=new,
        allowed_set_gram_error=h0,
        deviation_gram_bound=ynorm,
        allowed_set_gram_matrix=hmatrix,
        deviation_gram_matrix=ymatrix,
        weights=dict(allowed=hw, deviation=yw),
        relative_variances=variance,
    )
