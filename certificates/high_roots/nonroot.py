"""Exact A/B cylinders, free-edge covers and compressed cost for the ten nonroot cuts."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product, permutations
from physical import cut, r_of, E, R_full, iv
from math import prod


def ceiling(q):
    return -(-q.numerator // q.denominator)


def cost(n, adj, V, W, free, Cx, Cz):
    if Cx & V or Cz & W or any(i not in Cx and j not in Cz for i, j in free):
        raise ArithmeticError("Cover invalid")
    ex = sum(j in adj[i] for i, j in combinations(V, 2)) + sum(
        j in adj[i] for i, j in combinations(W, 2)
    )
    ex += (
        sum(len(adj[i] & Cx) for i in V)
        + sum(len(adj[j] & Cz) for j in W)
        + sum(i in V or j in W for i, j in free)
    )
    scaled = 0
    for axis, witness, cover in ((0, V, Cx), (1, W, Cz)):
        rest = set(range(n)) - witness - cover
        for u in rest | cover:
            h = sum(e[axis] == u for e in free)
            group = cover if u in cover else rest
            q = len(adj[u] & group)
            prior = 0 if u in cover else len(adj[u]) - q
            scaled += ceiling(
                Fraction(2 ** (h + prior + 20) * (2 ** (q + 1) - 1), q + 1)
            )
    return ex, scaled


@lru_cache(None)
def partition(name):
    c = cut(name)
    n = c["n"]
    adj = c["adj"]
    edges = [(i, j) for j in range(n) for i in sorted(c["N"][j])]
    m = len(edges)
    assert m == c["m"]
    all_edges = set(edges)
    rank = {e: i for i, e in enumerate(edges)}
    allv = set(range(n))
    states = set()
    mass = 0
    classes = Counter()
    joint = {k: Counter() for k in "AB"}

    def add(family, P, A, V, W, mult):
        nonlocal mass
        if P & A:
            raise ArithmeticError("Cylinder overlap")
        state = (frozenset(P), frozenset(A))
        if state in states:
            raise ArithmeticError("Duplicate class")
        states.add(state)
        free = all_edges - P - A
        rectangle = set(product(V, W))
        assert len(V) == len(W) == 2 and P <= rectangle and not rectangle & free
        assert any(set(zip(V, order)) <= P for order in permutations(W))
        assert mult == (2 if rectangle <= P else 1)

        Cx = {i for i, j in free if j in W}
        Cz = {j for i, j in free if i in V}
        choices = (
            [cost(n, adj, V, W, free, Cx, Cz)]
            if family == "A"
            else [
                cost(n, adj, V, W, free, Cx, allv - W),
                cost(n, adj, V, W, free, allv - V, Cz),
            ]
        )
        exponent, scaled = min(choices)
        bucket = (scaled + 2**20 - 1) // 2**20
        joint[family][bucket, exponent] += mult
        mass += 2 ** len(free)
        classes[family] += 1

    for i, e1 in enumerate(edges):
        x, y = e1
        prior = set(edges[:i])
        far = {e for e in edges if e[0] != x and e[1] != y}
        for e2 in edges[i + 1 :]:
            if e2[0] != x:
                continue
            for e3 in edges[i + 1 :]:
                if e3[1] != y:
                    continue
                P = {e1, e2, e3}
                A = (
                    prior
                    | far
                    | {e for e in edges if e[0] == x and rank[e] < rank[e2]}
                    | {e for e in edges if e[1] == y and rank[e] < rank[e3]}
                )
                add("A", P, A - P, {x, e3[0]}, {y, e2[1]}, 1)
        for e2 in edges[i + 1 :]:
            if e2 not in far:
                continue
            u, v = e2
            P0 = {e1, e2}
            A0 = prior | {e for e in far if rank[e] < rank[e2]}
            connectors = [e for e in ((x, v), (u, y)) if e in all_edges - A0]
            for mask in range(1 << len(connectors)):
                P = P0 | {e for j, e in enumerate(connectors) if mask >> j & 1}
                A = A0 | {e for j, e in enumerate(connectors) if not mask >> j & 1}
                add("B", P, A, {x, u}, {y, v}, 2 if (x, v) in P and (u, y) in P else 1)
    degrees = [sum(e[axis] == u for e in edges) for axis in (0, 1) for u in range(n)]
    terminal = 1 + m + sum(2**d - 1 - d for d in degrees)
    if mass + terminal != 2**m:
        raise ArithmeticError("Exact partition mass")
    grouped = {}
    for fam in "AB":
        for (bucket, exponent), count in joint[fam].items():
            pair = grouped.setdefault(bucket, [0, 0])
            pair[exponent % 2] += count * 2 ** (exponent // 2)
    return grouped


def bound(name, p):
    grouped = partition(name)
    if not grouped:
        return iv(0)
    c = cut(name)
    n = c["n"]
    r = r_of(p)
    special = sum(
        2
        ** (c["dtot"][i] + len(c["adj"][i] & c["N"][j]) + len(c["adj"][j] & c["N"][i]))
        for i in range(n)
        for j in range(n)
    )
    den = prod(1 - E(d, n, p) for d in c["d0"])
    ehalf = E(max(c["d0"]), n, p)
    assert den.gt(0) and ehalf.lt(1)
    l0 = R_full(c, p) ** 2 * (iv(special) / p).exp() / ((1 - ehalf) ** 2 * den)
    gamma = Fraction(n, p) + Fraction(max(c["dtot"]), 4) * r
    return (
        l0
        / p
        * sum(
            (a + iv(2).sqrt() * b) * (gamma * bucket).exp()
            for bucket, (a, b) in grouped.items()
        )
    )
