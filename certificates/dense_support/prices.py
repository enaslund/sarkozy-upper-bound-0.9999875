"""Frame, marginal, count, repair and mixture prices for the dense laws."""

from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb
from interval import iv, maximum, minimum


def coarse(t, n, r):
    a = (Fraction(t, 2) - 1) * 2**t + 1
    return a * r + 2**t * n * r**2


def graded(t, n, r, lower=True):
    a, b = ((t - 3) * 2 ** (t - 1) + 2, 2 ** (t - 1) - 1) if t else (0, 0)
    return a * r + (b + (n * 2**t if lower else 0)) * r**2


def adjacency(n, edges):
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    return neighbors


def stars(matrix):
    result = {}
    for side, rows in enumerate((matrix, zip(*matrix))):
        for i, row in enumerate(rows):
            nb = [j for j, v in enumerate(row) if v]
            for k in range(2, len(nb) + 1):
                for s in combinations(nb, k):
                    c = Fraction((-1) ** k if side == 0 else 1)
                    for j in s:
                        c *= row[j]
                    result[side, i, s] = c
    return result


def check_psd(matrix):
    n = len(matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i))
    for k in range(n):
        pivot = matrix[k][k]
        assert pivot >= 0
        if pivot == 0:
            assert all(matrix[i][k] == 0 for i in range(k + 1, n))
            continue
        for i in range(k + 1, n):
            scale = matrix[i][k] / pivot
            for j in range(i, n):
                matrix[j][i] -= scale * matrix[j][k]
                matrix[i][j] = matrix[j][i]


def check_matrix(old, mixture, sym, skew):
    """Four rational Schur-complement tests at the two Fourier signs."""
    n = len(old)
    delta = [[-Fraction(old[i][j]) for j in range(n)] for i in range(n)]
    higher = Counter({k: -v for k, v in stars(old).items()})
    for weight, matrix in mixture:
        for i in range(n):
            for j in range(n):
                delta[i][j] += weight * matrix[i][j]
        for key, c in stars(matrix).items():
            higher[key] += weight * c
    supports = {s for _, _, s in higher}
    for is_skew, cap in ((False, sym), (True, skew)):
        rows = [
            [
                (higher[1, i, s] + (-1 if is_skew else 1) * higher[0, i, s])
                * Fraction(1, 2)
                for s in supports
            ]
            for i in range(n)
        ]
        gram = [[sum(v * w for v, w in zip(x, y)) / cap for y in rows] for x in rows]
        for sign in (-1, 1):
            realified = [[Fraction(0) for _ in range(2 * n)] for _ in range(2 * n)]
            for i in range(n):
                for j in range(n):
                    real = (cap if i == j else 0) - gram[i][j]
                    imag = 0
                    if is_skew:
                        real += sign * (delta[i][j] + delta[j][i]) / 2
                    else:
                        imag = sign * (delta[i][j] - delta[j][i]) / 2
                    realified[i][j] = realified[n + i][n + j] = real
                    realified[n + i][j], realified[i][n + j] = imag, -imag
            check_psd(realified)


def frame(adj, supports, r):
    n = len(adj)
    q = r * r

    @lru_cache(None)
    def weight(key):
        if key[0] == "vertices":
            return r * (1 + q).sqrt() / (1 - q)
        if key[0] == "vertex":
            _, m, inside = key
            a = (
                (m + 1) * r + (m - 1) * q
                if not inside
                else 2 * q
                if m == 2
                else (m - 2) * r + m * q
            )
            return a / (1 - q)
        _, d, c, m, k, t = key
        density = 2**t / (1 - graded(t, n, r))
        first = iv(0) if d == 1 else q if d == 2 else (d - 1) * r
        return (first + (c + (m - 1) * (k - 1)) * q + r * (density - 1).sqrt()) / (
            1 - q
        )

    sets = [frozenset(s) for s in sorted(supports)]
    rows = [Counter() for _ in range(n + len(sets))]
    for i in range(n):
        rows[i]["vertices",] = n - 1
    for l, s in enumerate(sets):
        for i in range(n):
            key = ("vertex", len(s), i in s)
            rows[i][key] += 1
            rows[n + l][key] += 1
        for j, t in enumerate(sets[:l]):
            diff = s ^ t
            key = (
                "features",
                len(diff),
                len(s & t),
                min(len(s), len(t)),
                max(len(s), len(t)),
                min(len(adj[v]) for v in diff),
            )
            rows[n + j][key] += 1
            rows[n + l][key] += 1
    return 1 + maximum(
        sum((c * weight(k) for k, c in row.items()), iv(0)) for row in rows
    )


def marginal(adj, coefficients, r, ratio):
    n = len(adj)

    @lru_cache(None)
    def pivot(m, d, h):
        def estimate(a, b, s):
            def direction(i, j):
                g = i - i % 2
                return (
                    g * (i + j - s - 1)
                    + i * ((i - 2) * r + r * r)
                    + (max(j - 1, 0) * r + i * r * r if i % 2 else 0)
                )

            return minimum(
                [direction(a, b), direction(b, a)] if b >= 2 else [direction(a, b)]
            )

        total = iv(d - h) + d * (m - 1) * r + 2**d * (n - 1) * m * r
        for a in range(2, d + 1):
            for s in range(max(0, a - d + h), min(a, h) + 1):
                total += comb(h, s) * comb(d - h, a - s) * estimate(m, a, s)
        lower = (
            sum(comb(d, k) * (k - 1) for k in range(3, d + 1)) * r
            + (comb(d, 2) + 2**d * n) * r * r
        )
        return total / (1 - lower)

    bounds = []
    for side in (0, 1):
        sums = Counter()
        for (t, i, s), c in coefficients.items():
            if t == side and len(s) >= 3:
                sums[s] += c
        supports = [frozenset(s) for s, c in sums.items() if c]
        diag, piv = {}, {}
        for s in supports:
            internal = sum(j in adj[i] for i, j in combinations(s, 2))
            diag[s] = minimum(
                [2**internal * ratio, iv((len(s) - 1) ** 2)]
                + [2 ** len(adj[j]) / (1 - coarse(len(adj[j]), n, r)) for j in s]
            )
            for j in s:
                piv[s, j] = pivot(len(s) - 1, len(adj[j]), len(s & adj[j]))
        roots = {s: v.sqrt() for s, v in diag.items()}
        square = sum((sums[tuple(sorted(s))] ** 2 * diag[s] for s in supports), iv(0))
        for s, t in combinations(supports, 2):
            cross = minimum(
                [piv[s, j] * roots[t] for j in s - t]
                + [piv[t, j] * roots[s] for j in t - s]
            )
            square += (
                2 * abs(sums[tuple(sorted(s))] * sums[tuple(sorted(t))]) * r * cross
            )
        bounds.append(r * square.sqrt())
    return maximum(bounds)


def count_order(adj, pins, order, r):
    seen = set(pins)
    assert sorted(order) == sorted(set(range(len(adj))) - seen)
    low, up = iv(0), iv(0)
    for i in order:
        t, z = len(adj[i] & seen), len(seen)
        e = graded(t, z, r)
        assert e.lt(1)
        low -= (1 - e).ln()
        up += graded(t, z, r, False)
        seen.add(i)
    return low, up


def component(half, old, new, remainders, witness, r):
    n = len(old)
    adj = adjacency(n, half)
    k0 = Fraction(2803, 500)
    ks, ka = map(Fraction, (witness["sym"], witness["skew"]))
    st = [stars(old), stars(new)]
    gamma = frame(adj, {s for h in st for _, _, s in h}, r)
    half_low, _ = count_order(adj, (), witness["half_order"], r)
    ratio = iv(1)
    for nb in adj:
        e = coarse(len(nb), n, r)
        ratio *= (1 + e) / (1 - e)
    raw, counts = {}, {}
    for side, mat, star, rem, k in zip(
        ("old", "new"), (old, new), st, remainders, (k0, k0 + ks + ka)
    ):
        edges = set(half) | {(i + n, j + n) for i, j in half}
        edges.update((i, j + n) for i in range(n) for j in range(n) if mat[i][j])
        full_adj = adjacency(2 * n, edges)
        orders = witness["orders"][side]
        full = count_order(full_adj, (), orders[0], r)
        cond = [
            count_order(full_adj, range(n * t, n * (t + 1)), orders[1 + t], r)
            for t in (0, 1)
        ]
        lower = maximum(c[0] + half_low + full[1] for c in cond)
        counts[side] = (full, cond, lower)
        two = sum(abs(c) for (_, _, s), c in star.items() if len(s) == 2)
        higher = sum(
            abs(c) * (len(s) - 1) for (_, _, s), c in star.items() if len(s) > 2
        )
        eps = two * r * r + higher * r + rem
        assert eps.lt(Fraction(1, 2))
        z = 1 - eps
        centered = (gamma * k * r + rem) / z
        u = (marginal(adj, star, r, ratio) + rem) / z
        raw[side] = rem, z, centered, u, eps * centered
    a, b = counts["old"], counts["new"]
    uerr = (
        maximum(
            x
            for c, d in zip(a[1], b[1])
            for x in (c[1] + d[0] + b[0][1] + a[0][0], d[1] + c[0] + a[0][1] + b[0][0])
        ).exp()
        - 1
    )
    assert uerr.lt(1)
    rem, z, centered, u, _ = raw["new"]
    ell = b[2]
    inv = ell.exp() * (rem / z + u**2)
    assert inv.lt(1)
    ksup = (2 ** sum(bool(v) for row in new for v in row) * (2 * ell).exp() / z).sqrt()
    err_rhs = (1 + inv) * (ell / 2).exp() * (raw["old"][3] + u)
    f = minimum(
        2 * j * uerr + ksup * inv ** (2 * j - 1) * err_rhs / (1 - inv**2)
        for j in range(1, 6)
    )
    assert (2 * f).lt(1)
    error = sum((v[0] + v[4] for v in raw.values()), iv(0)) + 2 * f * (centered + u)
    transport = a[2].exp()
    oldcap = transport * (raw["old"][2] + raw["old"][3] ** 2)
    return error, oldcap, transport, gamma


def priced(ks, ka, r, error, oldcap, transport, gamma):
    sym = transport * (gamma * ks * r + error)
    skew = transport * (gamma * ka * r + error)
    cap = oldcap + sym + skew
    assert cap.lt(Fraction(1, 2)) and (oldcap**2 + cap**2 - min(ks, ka) * r).lt(0)
    return sym / r, skew / r
