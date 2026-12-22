"""Price the verified nonstar leaf signatures by Corollary 16.11 and Lemma 16.12."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from math import ceil, prod

from geometry import DATA, LEAN, lean_list
from interval import iv

ANCHORS = sorted({2**b for b in range(47, 53)} | {167 * 2**40} |
                 {j * 2**42 for j in (40, 42, 43, 44, 46, 48, 50, 52, 56, 60, 80, 96)})
SCALE = 2**48


def graded(t, excluded, p, r):
    if t == 0:
        return iv(Fraction(excluded, p))
    return ((t - 3) * 2**(t - 1) + 2) * r + Fraction(2**(t - 1) - 1 + excluded * 2**t, p)


def signature_maxima(root):
    """The leaf factors of Corollary 16.11, including forced coincidences at free partners."""
    a = [[len(root.adj[i] & root.cross[j]) for j in root.vertices] for i in root.vertices]
    tables = []
    for cover in (False, True):
        maxima = [0] * 21
        for i in root.vertices:
            row = [2**(a[i][j] + (a[j][i] if cover else 0)) for j in root.vertices]
            prices = sorted(row[j] for j in root.cross[i])
            for s in range(21):
                forced = max(0, s - root.inner_degree[i])
                assert forced <= len(prices)
                value = sum(row) - Fraction(sum(prices[:forced]), 2)
                maxima[s] = max(maxima[s], value)
        assert all(maxima[s] <= 2 * maxima[s + 1] for s in range(20))
        tables.append(maxima)
    return tables


class Coefficients:
    def __init__(self, root):
        self.degrees = Counter(root.inner_degree)
        self.n = root.n
        self.max_degree = max(self.degrees)
        bounds = json.loads((DATA / "anchors.json").read_text())[root.name]
        assert [row[0] for row in bounds] == ANCHORS and len(ANCHORS) == 19
        self.bounds = [[Fraction(x) for x in row[1:]] for row in bounds]
        if root.name == "LL20":
            source = (LEAN / "UpperCapsPaper/TableData.lean").read_text()
            assert [(p, *(ceil(x) for x in row)) for p, row in zip(ANCHORS, self.bounds)] == lean_list(source, "ll20Anchors")
        integers = json.loads((DATA / f"{root.name}_sums.json").read_text())["tables"]
        factors = list(map(int, (DATA / f"{root.name}_factors.txt").read_text().split()))
        assert factors[:3] == [19, self.n, 20] and len(factors) == 4 + 19 * 161
        assert len(integers) == 19
        maxima = signature_maxima(root)
        for j, p in enumerate(ANCHORS):
            r = 1 / iv(p).sqrt()
            worst = graded(self.max_degree, self.n, p, r)
            assert worst.lt(1)
            bases = [0] * 160
            for offset, excluded, table in zip((0, 80), (self.n, 2 * self.n), maxima):
                for s, value in enumerate(table):
                    factor = (1 + graded(s, excluded, p, r) + value * Fraction(2**s, p)) / (1 - worst)
                    bases[offset + s] = ceil(Fraction(factor.sqrt().hi) * SCALE)
            assert factors[4 + j * 161:4 + (j + 1) * 161] == [j, *bases]
            assert len(integers[j]) == 3 and all(len(pair) == 2 for pair in integers[j])
            for k, pair in enumerate(integers[j], 2):
                even, odd = map(int, pair)
                assert even >= 0 and odd >= 0
                value = ((even + iv(2).sqrt() * odd) / SCALE**(2 * (self.n - k))
                         * self.full(p)**2 / (1 - worst)**k)
                upper = self.bounds[j][k - 2]
                assert Fraction(value.hi) <= upper and ceil(value.lo) == ceil(upper), (root.name, p, k)

    @lru_cache(None)
    def full(self, p):
        r = 1 / iv(p).sqrt()
        errors = {d: graded(d, self.n, p, r) for d in self.degrees}
        assert all(e.lt(1) for e in errors.values())
        return prod(((1 + e) / (1 - e))**self.degrees[d] for d, e in errors.items())

    @lru_cache(None)
    def common(self, p):
        worst = graded(self.max_degree, self.n, p, 1 / iv(p).sqrt())
        return self.full(p)**2 / (1 - worst)**self.n

    def nonstar(self, p):
        j = bisect_right(ANCHORS, p) - 1
        assert 0 <= j < len(ANCHORS) - 1
        left, right = ANCHORS[j:j + 2]
        if p == left:
            coefficients = list(map(iv, self.bounds[j]))
        else:
            t = (iv(p).ln() - iv(left).ln()) / (iv(right).ln() - iv(left).ln())
            assert t.gt(0) and t.lt(1)
            coefficients = []
            for a, b in zip(self.bounds[j], self.bounds[j + 1]):
                log_sum = (1 - t) * (iv(a) / self.common(left)).ln() + t * (iv(b) / self.common(right)).ln()
                coefficients.append(self.common(p) * log_sum.exp())
        r = 1 / iv(p).sqrt()
        return sum(value * r**k for k, value in enumerate(coefficients, 2))
