"""Physical chambers, latent patterns and the twelve query projections."""

from itertools import product

ROT = lambda j: (j + (2 if j % 2 == 0 else -2)) % 6
REL = lambda x, y: (y - x) % 6 in (0, 1, 5) or y == ROT(x)
PATS = {
    "F0": (0, 1, 2, 2, 1, 0),
    "F1": (1, 0, 0, 1, 2, 2),
    "F2": (2, 2, 1, 0, 0, 1),
    "E0": (0, 1, 1, 2, 2, 0),
    "E1": (0, 0, 1, 1, 2, 2),
}
for parity in (0, 1):
    for k in range(3):
        PATS[f"G{parity}{k}"] = tuple(int(v == k) for v in PATS[f"E{parity}"])
PATS["C"] = (0,) * 6


def Gminus():
    """G^- on W: both coordinates move (u_i != v_i, R(u_i,v_i)) and some coordinate rotates."""
    E = set()
    for u, v in product(product(range(6), repeat=2), repeat=2):
        if all(u[i] != v[i] and REL(u[i], v[i]) for i in (0, 1)) and any(
            v[i] == ROT(u[i]) for i in (0, 1)
        ):
            E.add((u, v))
    return E


def rot_H0(a, c):  # the rotation step inside H_0={0,1,2} is (0,2)
    return (a, c) == (0, 2)


def rhoFF():
    """Constraints induced by G^- on {0,1,2}^2 (the clean-cut half of the F^- law)."""
    E = set()
    R3 = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}
    for (a, b), (c, d) in product(product(range(3), repeat=2), repeat=2):
        if a != c and b != d and (a, c) in R3 and (b, d) in R3 and (rot_H0(a, c) or rot_H0(b, d)):
            E.add(((a, b), (c, d)))
    return E


def rhoEF():  # a[i,0] -> a[j,2], i != j   (rows = E objects, columns = F objects)
    return {((i, 0), (j, 2)) for i, j in product(range(3), repeat=2) if i != j}


def rhoFE():
    return {((0, i), (2, j)) for i, j in product(range(3), repeat=2) if i != j}


def Fminus_half():
    """F^-: the coordinate-0 plus half of G^- after the half-isomorphism, rows H_0 x columns Z/6."""
    E = set()
    R3 = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}
    for (a, b), (c, d) in product(product(range(3), range(6)), repeat=2):
        if a != c and b != d and (a, c) in R3 and REL(b, d) and (rot_H0(a, c) or d == ROT(b)):
            E.add(((a, b), (c, d)))
    return E


def Eminus():
    """E^-: (i,u) -> (j, rot u), i != j, rows i,j in {0,1,2}."""
    return {((i, u), (j, ROT(u))) for i, j in product(range(3), repeat=2) for u in range(6) if i != j}


def base(kind):
    if kind == "LL":
        return list(product(range(6), repeat=2)), Gminus()
    if kind == "FL":
        return list(product(range(3), range(6))), Fminus_half()
    if kind == "LF":
        v, g = base("FL")
        return [(b, a) for a, b in v], {((b, a), (d, c)) for (a, b), (c, d) in g}
    if kind == "EL":
        return list(product(range(3), range(6))), Eminus()
    if kind == "LE":
        v, g = base("EL")
        return [(b, a) for a, b in v], {((b, a), (d, c)) for (a, b), (c, d) in g}
    v = list(product(range(3), repeat=2))
    return v, {"FF": rhoFF(), "FE": rhoFE(), "EF": rhoEF(), "EE": set()}[kind]


def records():
    pats = {
        "L": tuple(range(6)),
        **{k: v for k, v in PATS.items() if k != "C"},
        "C0": PATS["C"],
        "C1": PATS["C"],
    }
    type_code = dict(L="L", F="D", E="S", G="R", C="C")
    degree = dict(L=0, F=1, E=1, G=2, C=3)
    queries = [((u, v), (ROT(u), ROT(v))) for u in (0, 5) for v in range(6)]
    for layers in (1, 2):
        for a, b in product(pats, repeat=2):
            kind = "".join("E" if t[0] in "GEC" else t[0] for t in (a, b))
            vertices, edges = base(kind)
            index = {v: i for i, v in enumerate(sorted(vertices))}
            n = len(vertices)
            old = {
                (index[u] + z * n, index[v] + w * n)
                for u, v in edges
                for z, w in product(range(layers), repeat=2)
            }
            needed = {
                (index[pats[a][u], pats[b][v]], index[pats[a][s], pats[b][t]] + (layers - 1) * n)
                for (u, v), (s, t) in queries
            }
            internal = {e for e in old if e[0] // n == e[1] // n}
            assert all(i != j and (j, i) not in old for i, j in old)
            if layers == 2:
                assert all(i < n <= j for i, j in needed)
                assert not any((j, i) in needed for i, j in needed)
            yield dict(
                record=a + b,
                state=type_code[a[0]] + type_code[b[0]],
                kind=kind,
                layers=layers,
                power=degree[a[0]] + degree[b[0]] + int(layers == 1),
                accepted=needed <= old,
                n=n,
                old=sorted(old),
                new=sorted(internal | needed),
                half_edges=sorted(e for e in internal if e[0] < n),
                new_cross=len(needed),
            )
