"""Insertion orders, count bounds and actual-marginal correlation for each field graph."""

from functools import lru_cache
from fractions import Fraction as F
import random
from interval import Iv, maximum as largest


def count_coeff(t):
    return ((t - 3) * 2 ** (t - 1) + 2, 2 ** (t - 1) - 1) if t else (0, 0)


def error(t, n, r, lower=True):
    a, b = count_coeff(t)
    return a * r + (b + (n * 2**t if lower else 0)) * r * r


def adjacency(n, edges):
    out = [set() for _ in range(n)]
    for u, v in edges:
        out[u].add(v)
        out[v].add(u)
    return out


@lru_cache(None)
def profile(n, edges, pins=()):
    adj = adjacency(n, edges)
    pins = set(pins)
    free = set(range(n)) - pins
    candidates = [sorted(free), sorted(free, reverse=True)]
    for seed in range(16):
        rng = random.Random(seed)
        left = set(free)
        deleted = []
        while left:
            ds = {v: len(adj[v] & (left | pins)) for v in left}
            m = min(ds.values())
            cs = sorted(v for v in left if ds[v] == m)
            v = cs[0] if seed == 0 else rng.choice(cs)
            left.remove(v)
            deleted.append(v)
        candidates.append(list(reversed(deleted)))

    def data(order):
        assert len(order) == n - len(pins) and set(order) == set(range(n)) - pins
        done = set(pins)
        steps = []
        for v in order:
            steps.append((v, len(adj[v] & done), len(done)))
            done.add(v)
        return dict(
            order=order,
            steps=steps,
            leading=sum(count_coeff(t)[0] for v, t, z in steps),
            second=sum(count_coeff(t)[1] + z * 2**t for v, t, z in steps),
        )

    return min(map(data, candidates), key=lambda d: (d["leading"], d["second"], d["order"]))


def counts(n, edges, pins, p):
    r = 1 / Iv.of(p).sqrt()
    rec = profile(n, tuple(sorted(edges)), tuple(sorted(pins)))
    up = lo = Iv.of(0)
    for v, t, z in rec["steps"]:
        em = error(t, z, r)
        assert em.lt(1)
        up += error(t, z, r, False)
        lo -= (1 - em).ln()
    return dict(upper=up, lower=lo, profile=rec)


def correlation(n, edges, left, right, p):
    adj = adjacency(n, edges)
    left = list(left)
    right = list(right)
    free = left + right
    assert set(left).isdisjoint(right)
    r = 1 / Iv.of(p).sqrt()
    degrees = list(map(len, adj))
    delta = max(degrees[v] for v in free)
    omega = error(delta, n, r)
    conn = error(delta + 1, 2 * n, r)
    assert omega.lt(F(1, 2)) and conn.lt(1)
    inflation = (1 + omega) / (1 - omega) ** 2
    rows = {v: Iv.of(0) for v in free}
    cross = {v: Iv.of(0) for v in free}
    L = set(left)
    for i, u in enumerate(free):
        for v in free[i + 1 :]:
            edge = v in adj[u]
            w = Iv.of(2 ** (degrees[u] + degrees[v] - (2 if edge else 0))).sqrt()
            value = inflation * w * (1 + r if edge else r)
            rows[u] += value
            rows[v] += value
            if (u in L) != (v in L):
                cross[u] += value
                cross[v] += value
    q = largest(list(rows.values()))
    assert (r * q).lt(1)
    direct = (largest([cross[v] for v in left]) * largest([cross[v] for v in right])).sqrt()
    remainder = Iv.of(len(left) * len(right)).sqrt() * r * q * q / (1 - r * q)
    rho = r * (direct + remainder)
    assert rho.lt(1)
    return dict(
        correlation=rho,
        coefficient=direct + remainder,
        omega=omega,
        connectivity=conn,
        influence=r * q,
        direct=direct,
        remainder=remainder,
    )
