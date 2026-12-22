"""Route A endpoint errors computed from the physical half graph and nonstar partition."""

from fractions import Fraction as F
from math import prod, comb
from physical import (
    cut,
    iv,
    r_of,
    smaller,
    largest,
    E,
    delta_small,
    consistent,
    ratio_pm,
    R_full,
    deviation_ratios,
)
from model import matrices
from local_variance import refine
from root_terms import terms, collisions
from nonroot import bound as nonroot_bound


def frame(name, p, classes):
    c = cut(name)
    n = c["n"]
    adj = c["adj"]
    N = c["N"]
    cross = c["r"]
    d0 = c["d0"]
    dt = c["dtot"]
    r = r_of(p)
    pp = iv(F(p, p - 1))
    assert all(a + b == d for a, b, d in zip(d0, cross, dt))
    assert p > 4 * n * n and E(max(dt), 2 * n, p).lt(1)
    rc = prod(ratio_pm(t, 2 * n, p) ** h for t, h in c["rec"]["hist"].items())
    ds = [delta_small(d, 2 * n, p) for d in dt]
    dm = [delta_small(d, n, p) for d in d0]
    nds = largest(
        sum((smaller(ds[i], ds[j]) for j in range(n) if j not in N[i]), iv(0))
        for i in range(n)
    )
    ndm = largest(
        iv(d0[i])
        + sum(
            (smaller(dm[i], dm[j]) for j in range(n) if j != i and j not in adj[i]),
            iv(0),
        )
        for i in range(n)
    )
    ev = F(n - 1, p - 1) + pp * r * ndm
    eh = [E(t, n, p) for t in cross]
    assert all(x.lt(1) for x in eh)
    dev = deviation_ratios(name, p)
    zeta = rc * R_full(c, p) - 1 + iv(n) / ((p - n) * r)
    theta = largest((rc * 2**d / (1 - E(d, n, p)) - 1).sqrt() for d in d0)
    neq = r * theta * (2 ** max(cross) - 1) * sum(2**d - 1 for d in cross)
    gamma = iv(0)
    for i, (e, d) in enumerate(zip(eh, cross)):
        ratio = 1 + dev[i]
        dk = largest((ratio / (1 - e) - 1, 1 - 1 / ((1 + e) * ratio)))
        gamma += 2**d * (1 + e) * dk * dk + F(n * 4**d, p)
    ehs = {}
    etaq = {}
    mats = {}
    rem = {}
    for mod in classes:
        hrows = []
        xrows = []
        for i in range(n):
            base = 2 ** cross[i] / (1 - eh[i])
            hrow = base * eh[i]
            xrow = base * dev[i] * dev[i]
            for j in range(n):
                if i == j or not consistent(c, i, j, mod):
                    continue
                u = E(len(N[i] | N[j]), n, p)
                mult = 2 ** len(N[i] & N[j])
                ou = (1 + u) / ((1 - eh[i]) * (1 - eh[j]))
                lo = 1 - (1 - u) / ((1 + eh[i]) * (1 + eh[j]))
                hrow += mult * largest((ou - 1, lo))
                xrow += mult * ou * (dev[i] + dev[j] + dev[i] * dev[j])
            hrows.append(hrow)
            xrows.append(xrow)
        h = largest(hrows) + largest(xrows)
        ehs[mod] = h
        mt = matrices(name, mod)
        mats[mod] = mt
        etaq[mod] = iv(mt["nDE"]) / (p - 1) + pp * nds + iv(n) / ((p - 1) * r)
        rem[mod] = 2 * (gamma * (mt["lH"] + h)).sqrt() + gamma
    return dict(
        epsV=ev,
        epsH=ehs,
        eps_neq=neq,
        Ehat2=gamma,
        etaQ=etaq,
        mats=mats,
        eps_rem=rem,
        zeta=zeta,
    )


def components(name, bits, classes):
    p = 2**bits
    c = cut(name)
    n = c["n"]
    r = r_of(p)
    stdstar = (
        sum(sum(comb(d, s) * (s - 1) for s in range(3, d + 1)) for d in c["r"]) * r
    )
    pairs = iv(sum(comb(d, 2) for d in c["r"])) / p
    root = name in ("LL20", "LL22")
    if root:
        raw, marginal, mean, counts = terms(name, bits)
    else:
        raw = nonroot_bound(name, p)
        marginal = stdstar
        counts = None
    native, collision = collisions(name, p, counts)
    epsz = 2 * (pairs + stdstar) + raw + native
    if root:
        epsz = smaller(epsz, mean + raw + collision)
    assert epsz.lt(F(1, 2)), (name, bits, "epsZ", epsz)
    rz = 1 / (1 - epsz)
    rho = rz * (marginal + raw + collision)
    cp = (rz * (raw + collision) + rho * rho) / r
    co = frame(name, p, classes)
    den = prod(1 - E(d, n, p) for d in c["d0"])
    assert den.gt(0)
    rp = prod((1 + E(t, 2 * n, p)) ** h for t, h in c["rec"]["hist"].items()) * rz / den
    co.update(Rplus=rp, eps_rho=rho, cperp=cp, epsZ=epsz)
    if root:
        assert set(classes) == {1, 3}
        co["zeta"] = smaller(co["zeta"], R_full(c, p) - 1 + n / ((p - n) * r) + rho)
        return refine(name, p, co)
    eb = {}
    pp = iv(F(p, p - 1))
    for mod, mt in co["mats"].items():
        nd = mt["nDE"]
        parity = co["zeta"] * mt["lHn"] if mod == 1 else iv(0)
        err = co["epsH"][mod] + co["eps_neq"] + co["eps_rem"][mod] + parity
        eb[mod] = (
            (rp * pp - 1) * mt["lHplus"]
            + rp * pp * err
            + co["epsV"] * nd * nd
            + 2 * nd * co["etaQ"][mod]
        )
    return dict(co, etaB=eb)
