"""Frame, star and coincidence bounds for the two class-three root cuts."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, lcm, prod

from coefficients import graded
from interval import Iv, iv


def coarse(t, excluded, p, r):
    a = (t - 2) * 2**(t - 1) + 1 if t else 0
    return a * r + Fraction(excluded * 2**t, p)


def upper_max(values):
    # We only use the upper end of each majorant downstream.
    values = list(values)
    return Iv(max(x.lo for x in values), max(x.hi for x in values))


def star(groups, even, p, r):
    square, prefix, mean = iv(0), iv(0), iv(abs(even))
    for d, a, abs_sum, u, v, w, x in groups:
        half = Fraction(d, 2)
        error = graded(d, 36, p, r)
        assert error.lt(1)
        second = 2**d * (2 * u * v + (half + 1) * u**2 + abs_sum**2 + r * (2 * w * x + half * w**2))
        norm_squared = (a + r * second) / (1 - error)
        first = 2**d * (v + half * u + r * (x + (half + 35) * w)) / (1 - error)
        square += norm_squared + 2 * r * first * prefix
        prefix += norm_squared.sqrt()
        mean += first
    return r * square.sqrt(), mean / p


def positive_definite(matrix):
    """Sylvester's criterion by fraction-free elimination of a symmetric matrix."""
    size = len(matrix)
    scale = lcm(*(q.denominator for row in matrix for q in row))
    assert all(matrix[i][j] == matrix[j][i] for i in range(size) for j in range(i))
    a = [[int(q * scale) for q in row] for row in matrix]
    prior = 1
    for k in range(size):
        pivot = a[k][k]
        assert pivot > 0, ("Schur leading minor", k)
        for i in range(k + 1, size):
            for j in range(i, size):
                a[i][j], rem = divmod(a[i][j] * pivot - a[k][i] * a[k][j], prior)
                assert rem == 0
        prior = pivot


class Frame:
    def __init__(self, root):
        self.root = root
        self.inner = root.inner_degree
        self.cross = root.cross_degree
        self.h_norm = max(sum(map(abs, row)) for row in root.H)
        self.cross_norm = max(self.cross)
        self.cross_rows = [Counter(self.cross[j] for j in root.vertices if j not in root.cross[i])
                           for i in root.vertices]
        self.inner_rows = [Counter(min(self.inner[i], self.inner[j]) for j in root.vertices
                                   if j != i and j not in root.adj[i]) for i in root.vertices]
        self.h_rows = []
        for i in root.vertices:
            row = Counter()
            for j in root.vertices:
                common = root.cross[i] & root.cross[j]
                if j != i and all(root.sig[k][i] == root.sig[k][j] for k in common):
                    row[(self.cross[i], self.cross[j], len(common))] += 1
            self.h_rows.append(row)

    def errors(self, p):
        n = self.root.n
        r = 1 / iv(p).sqrt()
        @lru_cache(None)
        def e(t):
            return coarse(t, n, p, r)
        @lru_cache(None)
        def delta(t):
            return (e(t) + e(t + 1)) / (1 - e(t))
        @lru_cache(None)
        def beta(a, b, h):
            return 2**h * ((1 + e(a + b - h)) / ((1 - e(a)) * (1 - e(b))) - 1)
        assert coarse(20, 2 * n, p, r).lt(1) and p > 4 * n**2
        pp = Fraction(p, p - 1)
        hd = upper_max(2**a * e(a) / (1 - e(a)) + sum(v * beta(*key) for key, v in row.items())
                       for a, row in zip(self.cross, self.h_rows))
        imax = max(self.inner)
        theta = (2**imax / (1 - e(imax)) - 1).sqrt()
        neq = r * theta * (2**self.cross_norm - 1) * sum(2**a - 1 for a in self.cross)
        e2 = sum(2**a * (1 + e(a)) * (e(a) / (1 - e(a)))**2 + Fraction(n * 4**a, p) for a in self.cross)
        rem = 2 * (e2 * (self.h_norm + hd)).sqrt() + e2
        eb = (pp - 1) * self.h_norm + pp * (hd + neq + rem)
        dm = upper_max(iv(a) + sum(v * delta(t) for t, v in row.items())
                       for a, row in zip(self.inner, self.inner_rows))
        ev = Fraction(n - 1, p - 1) + pp * r * dm
        row_max = upper_max(sum((v * delta(t) for t, v in row.items()), iv(0)) for row in self.cross_rows)
        col_max = upper_max((n - a) * delta(a) for a in self.cross)
        gamma = n / ((p - 1) * r) + pp * (row_max * col_max).sqrt() + Fraction(self.cross_norm, p - 1)
        aerr = eb + 2 * self.cross_norm * gamma + self.cross_norm**2 * ev
        cross = gamma + self.cross_norm * ev
        diag_error = sum(e(a)**2 * (self.root.H[j][j] + eb) for j, a in enumerate(self.cross))
        soft = 2 * (1 + ev).sqrt() * (r * diag_error.sqrt() + n * iv(sum(4**a for a in self.cross)).sqrt() / p)
        return ev, aerr, cross, soft

    def check_anchor(self, p, witness):
        ev, aerr, cross, _ = self.errors(p)
        s, alpha, beta, g = (Fraction(witness[k]) for k in ("s", "alpha", "beta", "g"))
        assert s > 0 and beta > 0 and g > 0
        assert Fraction((1 + ev + s).hi) <= alpha and Fraction((aerr + cross**2 / s).hi) <= beta
        # Multiply the Schur test by g. The other sign is the complex conjugate.
        n = self.root.n
        shift = g**2 / alpha - beta
        matrix = []
        for i in range(2 * n):
            row = []
            for j in range(2 * n):
                a, b = i % n, j % n
                if i // n == j // n:
                    value = (shift if a == b else 0) - self.root.residual[a][b]
                else:
                    value = (g if i >= n else -g) * self.root.sig[a][b]
                row.append(value)
            matrix.append(row)
        positive_definite(matrix)
        return g, alpha, beta, s


class Coincidences:
    def __init__(self, root):
        self.root = root
        self.single = Counter()
        for i in root.vertices:
            for j in root.vertices:
                merged = len(root.adj[i] & root.cross[j])
                w = {v: root.cross_degree[v] + int(i in root.adj[v] and j not in root.cross[v])
                     for v in root.vertices if v != i}
                left = set(w)
                removed = []
                while left:
                    v = min(left, key=lambda x: (w[x] + len(root.adj[x] & left), x))
                    removed.append(v)
                    left.remove(v)
                counts = Counter()
                seen = set()
                for v in reversed(removed):
                    counts[w[v] + len(root.adj[v] & seen)] += 1
                    seen.add(v)
                key = tuple(sorted(counts.items()))
                self.single[key] += 2**(root.cross_degree[i] - int(j in root.cross[i]) + merged)

    def multiple(self, orders):
        assert set(map(int, orders)) == set(range(2, max(self.root.inner_degree)))
        profiles = {}
        for key, order in orders.items():
            k = int(key)
            assert sorted(order) == list(self.root.vertices)
            seen = set()
            counts = Counter()
            for v in order:
                counts[min(20, self.root.cross_degree[v] + len(self.root.adj[v] & seen) + k)] += 1
                seen.add(v)
            profiles[k] = counts
        return profiles

    def bound(self, p, profiles):
        n = self.root.n
        r = 1 / iv(p).sqrt()
        denominator = prod((1 - coarse(d, n, p, r))**count for d, count in Counter(self.root.inner_degree).items())
        upper = [1 + coarse(t, 2 * n, p, r) for t in range(21)]
        assert denominator.gt(0)
        @lru_cache(None)
        def power(t, count):
            return upper[t]**count
        single = sum(c * prod(power(t, count) for t, count in profile) for profile, c in self.single.items()) / p
        kmax = max(self.root.inner_degree)
        x = iv(2**kmax).sqrt() * Fraction(sum(self.single.values()), p)
        assert x.lt(kmax + 1)
        multiple = sum(prod(power(t, c) for t, c in prof.items()) * x**k / factorial(k)
                       for k, prof in profiles.items())
        tail = upper[20]**n * x**kmax / (factorial(kmax) * (1 - x / (kmax + 1)))
        return (single + multiple + tail) / denominator
