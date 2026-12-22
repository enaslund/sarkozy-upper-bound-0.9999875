"""Physical half graphs and extremal count ratios used by Route A."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
sys.path.insert(0, str(HERE.parent / "root_caps"))
from geometry import rotation
from interval import iv, Iv as Iv, maximum as largest, minimum
from spectral import coarse


def alphabet(s):
    return range(6 if s == "L" else 3)


def relation(s, u, v):
    return u != v and (s == "E" or v in ((u + 1) % 6, (u - 1) % 6, rotation(u)))


def forward(s, u, v):
    return s != "E" and v == rotation(u)


@lru_cache(None)
def graph(state):
    a, b, layer = state
    assert a in "LFE" and b in "LFE" and layer in "21"
    V = list(product(alphabet(a), alphabet(b), range(int(layer))))
    E = {
        (i, j)
        for i, u in enumerate(V)
        for j, v in enumerate(V)
        if relation(a, u[0], v[0])
        and relation(b, u[1], v[1])
        and (forward(a, u[0], v[0]) or forward(b, u[1], v[1]))
    }
    assert all(i != j and (j, i) not in E for i, j in E)
    return V, E


@lru_cache(None)
def cut(name):
    state, coord = name[:3], int(name[3])
    V, E = graph(state)
    assert state[coord] == "L" if coord < 2 else state[2] == "2"
    ix = {v: i for i, v in enumerate(V)}
    pos = [v[coord] < (3 if coord < 2 else 1) for v in V]
    plus = [i for i, p in enumerate(pos) if p]
    minus = [i for i, p in enumerate(pos) if not p]
    theta = []
    for v in V:
        w = list(v)
        w[coord] = 5 - w[coord] if coord < 2 else 1 - w[coord]
        theta.append(ix[tuple(w)])
    assert [theta[i] for i in theta] == list(range(len(V)))
    assert {theta[i] for i in plus} == set(minus)
    assert {(theta[i], theta[j]) for i, j in E} == E
    n = len(plus)
    loc = {v: i for i, v in enumerate(plus)}
    sig = [
        [int((u, theta[v]) in E) - int((theta[v], u) in E) for v in plus] for u in plus
    ]
    assert all(sig[i][j] == -sig[j][i] for i in range(n) for j in range(n))
    ie = [(loc[i], loc[j]) for i, j in E if pos[i] and pos[j]]
    adj = [set() for _ in range(n)]
    for i, j in ie:
        adj[i].add(j)
        adj[j].add(i)
    degree = [0] * len(V)
    cross = [0] * len(V)
    ce = [(i, j) for i, j in E if pos[i] != pos[j]]
    for i, j in E:
        degree[i] += 1
        degree[j] += 1
    for i, j in ce:
        cross[i] += 1
        cross[j] += 1
    internal = [d - c for d, c in zip(degree, cross)]
    N = [frozenset(i for i in range(n) if sig[i][j]) for j in range(n)]
    d0 = list(map(len, adj))
    dtot = [degree[i] for i in plus]
    remain = set(range(n))
    ds = list(dtot)
    order = []
    hist = Counter()
    while remain:
        i = min(remain, key=lambda i: (ds[i], -len(adj[i] & remain), i))
        order.append(plus[i])
        hist[ds[i]] += 1
        remain.remove(i)
        for j in adj[i]:
            ds[j] -= 1
    rec = dict(
        V=V,
        E=sorted(E),
        deg=degree,
        pos=pos,
        plus=plus,
        minus=minus,
        CE=ce,
        cross=cross,
        internal=internal,
        n=len(V),
        Delta=max(degree),
        max_internal=max(internal),
        hist=dict(hist),
    )
    return dict(
        n=n,
        sig=sig,
        N=N,
        rec=rec,
        adj=adj,
        d0=d0,
        dtot=dtot,
        r=list(map(len, N)),
        m=len(ce),
        e_int=len(ie),
        iedges=ie,
        deletion_order=order,
    )


@lru_cache(None)
def r_of(p):
    return 1 / iv(p).sqrt()


@lru_cache(None)
def E(t, nn, p):
    return coarse(t, nn, p, r_of(p))


@lru_cache(None)
def ratio_pm(t, nn, p):
    err = E(t, nn, p)
    assert err.lt(1)
    return (1 + err) / (1 - err)


def R_full(c, p):
    return prod(ratio_pm(d, c["n"], p) for d in c["d0"])


@lru_cache(None)
def delta_small(t, nn, p):
    err = E(t, nn, p)
    assert err.lt(1)
    return (err + E(t + 1, nn, p)) / (1 - err)


def consistent(c, k, l, mod):
    return mod == 1 or all(
        c["sig"][j][k] == c["sig"][j][l] for j in c["N"][k] & c["N"][l]
    )


@lru_cache(None)
def deviation_ratios(name, p):
    c = cut(name)
    n = c["n"]
    loc = {v: i for i, v in enumerate(c["rec"]["plus"])}
    lab = [loc[v] for v in reversed(c["deletion_order"])]
    assert sorted(lab) == list(range(n))
    out = []
    for k in range(n):
        seen = {k}
        rat = iv(1)
        for i in lab:
            if i == k:
                continue
            rat *= ratio_pm(c["r"][i] + len(c["adj"][i] & seen), 2 * n, p)
            seen.add(i)
        out.append(rat - 1)
    return out


def hprime(t):
    return sum(comb(t, k) * (k - 1) for k in range(3, t + 1))


def e_plus(t, p):
    return hprime(t) * r_of(p) + iv(comb(t, 2)) / p


def e_minus(t, n, r):
    return hprime(t) * r + (comb(t, 2) + 2**t * n) * r * r


def smaller(*values):
    """The closed interval enclosing the minimum, including overlaps."""
    return minimum(values)
