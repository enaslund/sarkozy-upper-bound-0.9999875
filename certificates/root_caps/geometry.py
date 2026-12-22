"""The two cuts of the physical 72-slot root in lexicographic half-vertex order."""
import ast
from collections import Counter
from itertools import combinations, product
import json
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
LEAN = HERE.parents[1] / "lean/Sarkozy"


def lean_list(source, name):
    body = source.split(f"def {name} :", 1)[1].split(":=", 1)[1]
    return ast.literal_eval(body.strip().split("\n\n", 1)[0])


def rotation(x):
    return (x + (2 if x % 2 == 0 else -2)) % 6


def directed(x, y):
    pairs = list(zip(x[:2], y[:2]))
    return (all(b in ((a + 1) % 6, (a - 1) % 6, rotation(a)) for a, b in pairs)
            and any(b == rotation(a) for a, b in pairs))


class Root:
    def __init__(self, name):
        self.name = name
        axis = {"LL20": 0, "LL22": 2}[name]
        vertices = list(product(range(6), range(6), range(2)))
        half = [x for x in vertices if x[axis] < (3 if axis == 0 else 1)]
        def mirror(x):
            a, b, layer = x
            return (5 - a, b, layer) if axis == 0 else (a, b, 1 - layer)
        self.n = len(half)
        self.vertices = range(self.n)
        self.sig = [[int(directed(x, mirror(y))) - int(directed(mirror(y), x))
                     for y in half] for x in half]
        self.adj = [{j for j, y in enumerate(half) if directed(x, y) or directed(y, x)} for x in half]
        self.cross = [{j for j, s in enumerate(row) if s} for row in self.sig]
        self.inner_degree = list(map(len, self.adj))
        self.cross_degree = list(map(len, self.cross))
        assert self.n == 36 and all(i + j == 20 for i, j in zip(self.inner_degree, self.cross_degree))
        assert all(self.sig[i][j] == -self.sig[j][i] for i in self.vertices for j in self.vertices)
        orders = json.loads((DATA / "orders.json").read_text())[name]
        self.norm_order = orders["norm_order"]
        self.mean_order = sorted(self.vertices, key=lambda i: (-self.inner_degree[i], i))
        perm = orders["tree_order"]
        assert sorted(perm) == sorted(self.norm_order) == list(self.vertices)
        graphs = (DATA / f"{name}_refine_graph.txt").read_text().splitlines()
        matrices = [list(map(int, line.split())) for line in graphs]
        assert matrices == [[self.n]] + [
            [int(j in family[i]) for j in perm] for family in (self.cross, self.adj) for i in perm]
        source = (LEAN / "SpectralD/RootTableData.lean").read_text()
        assert self.sig == lean_list(source, f"{name}_sigTable")
        columns = list(zip(*self.sig))
        shifted = [[prod(1 + a * b for a, b in zip(col, other)) for other in columns] for col in columns]
        assert shifted == lean_list(source, f"{name}_Htable")
        self.H = [[value - 1 for value in row] for row in shifted]
        # The remainder is the Gram matrix of Boolean monomials of degree at least two.
        self.residual = [[self.H[i][j] - sum(a * b for a, b in zip(columns[i], columns[j]))
                          for j in self.vertices] for i in self.vertices]
        signed = Counter()
        self.even = 0
        for col in columns:
            support = [i for i, sign in enumerate(col) if sign]
            self.even += (prod(1 + col[i] for i in support) + prod(1 - col[i] for i in support)) // 2 - 1
            for size in range(3, len(support) + 1):
                for subset in combinations(support, size):
                    signed[subset] += prod(col[i] for i in subset)
        self.supports = {subset: weight for subset, weight in signed.items() if weight}

    def pivot_groups(self, order):
        rank = {v: i for i, v in enumerate(order)}
        groups = [[0] * 6 for _ in order]
        for subset, weight in self.supports.items():
            pivot = max(subset, key=rank.__getitem__)
            s = len(subset) - 1
            h = 2 * (s // 2)
            a = abs(weight)
            terms = (a**2, a, a * h, a * (s - 1) * h, a * s, a * s**2)
            for j, value in enumerate(terms):
                groups[pivot][j] += value
        return [(self.inner_degree[i], *groups[i]) for i in order]
