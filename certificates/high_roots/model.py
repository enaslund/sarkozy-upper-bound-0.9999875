"""Construct all signed Boolean Grams and certify spectral-norm majorants."""

from functools import lru_cache
from fractions import Fraction as F
import json
from physical import cut, DATA
from spectral import positive_definite


def model(c, mod):
    n = c["n"]
    s = c["sig"]
    adj = c["adj"]
    D = [
        [0 if s[i][j] == 0 else 1 if mod == 1 else int(s[i][j]) for j in range(n)]
        for i in range(n)
    ]
    H = [[0] * n for _ in range(n)]
    HC = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            common = [v for v in range(n) if s[v][i] and s[v][j]]
            products = [1 if mod == 1 else int(s[v][i] * s[v][j]) for v in common]
            H[i][j] = (1 << len(common)) - 1 if all(x == 1 for x in products) else -1
            for mask in range(1, 1 << len(common)):
                if mask.bit_count() < 2:
                    continue
                vertices = [common[k] for k in range(len(common)) if mask >> k & 1]
                if all(any(v != u and v in adj[u] for v in vertices) for u in vertices):
                    z = 1
                    for k in range(len(common)):
                        if mask >> k & 1:
                            z *= products[k]
                    HC[i][j] += z
    HP = [[H[i][j] + (HC[i][j] if mod == 1 else 0) for j in range(n)] for i in range(n)]
    return D, H, HP, HC


def embed(re, im):
    return [a + [-x for x in b] for a, b in zip(re, im)] + [
        b + a for a, b in zip(re, im)
    ]


def gram(a):
    return [
        [sum(x * y for x, y in zip(col, other)) for other in zip(*a)] for col in zip(*a)
    ]


def majorant(matrix, upper, absolute=False):
    # Row sums also cover singular equality at e.g. identically zero matrices.
    t = F(upper)
    if t < max(sum(map(abs, row)) for row in matrix):
        for sign in (-1, 1) if absolute else (-1,):
            positive_definite(
                [
                    [(t if i == j else F(0)) + sign * a for j, a in enumerate(row)]
                    for i, row in enumerate(matrix)
                ]
            )
    return t


@lru_cache(None)
def matrices(name, mod):
    c = cut(name)
    n = c["n"]
    D, H, HP, HC = model(c, mod)
    DD = gram(D)
    HN = [[H[i][j] - DD[i][j] - HC[i][j] for j in range(n)] for i in range(n)]
    DH = D if mod == 1 else embed([[0] * n for i in range(n)], D)
    proposals = json.loads((DATA / "norms.json").read_text())[name][str(mod)]
    return dict(
        DE=D,
        DD=DD,
        H=H,
        Hplus=HP,
        iota=int(mod == 1),
        nDE=majorant(DH, proposals[0], True),
        lH=majorant(H, proposals[1]),
        lHplus=majorant(HP, proposals[2]),
        lHn=majorant(HN, proposals[3]),
    )
