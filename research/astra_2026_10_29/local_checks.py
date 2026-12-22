#!/usr/bin/env python3
"""Independent finite checks for the statements integrated into the paper.

Small-field identities check algebra, not all-prime operator estimates.
The latter are proved in the manuscript. Only exact integer/Fraction
arithmetic is used here.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def character(a, p):
    value = pow(a % p, (p - 1) // 2, p)
    return -1 if value == p - 1 else value


def rectangle():
    checks = 0
    for p in (3, 7):
        q = F(1, p)
        pairs = list(combinations(range(p), 2))
        columns = []
        for u, v in pairs:
            col = []
            for x in product(range(p), repeat=4):
                cu = [character(u - t, p) for t in x]
                cv = [character(v - t, p) for t in x]
                ku = prod(1 + s * c for s, c in zip((-1, -1, 1, 1), cu))
                kv = prod(1 + s * c for s, c in zip((-1, -1, 1, 1), cv))
                col.append((ku - 1) * (kv - 1) - sum(a*b for a, b in zip(cu, cv)))
            columns.append(col)
        for i, left in enumerate(pairs):
            for j in range(i, len(pairs)):
                right = pairs[j]
                z = left + right
                v4 = sum(prod(character(t-y, p) for t in z) for y in range(p))*q
                ts = [sum(prod(character(z[k]-y, p) for k in range(4) if k != omit)
                          for y in range(p))*q for omit in range(4)]
                gt = ((1-6*q+v4)**2-sum(ts)**2)**2
                gt -= sum(((1-3*q)**2-t*t)**2 for t in ts)
                gt += 6*(1-q)**4-3-8*((1-q)**3*(v4-q)+q)+4*v4+12*q*q
                shared = set(left) & set(right)
                correction = F(0)
                if len(shared) == 2:
                    correction = 210-1512*q+4020*q*q-3720*q**3
                elif shared:
                    u = next(iter(shared))
                    v = next(t for t in left if t != u)
                    w = next(t for t in right if t != u)
                    e, f = character(u-v, p), character(u-w, p)
                    h, s = e*f, e+f
                    t = sum(character((u-y)*(v-y)*(w-y), p) for y in range(p))*q
                    correction = (-28*(2+h)*q-24*t*t+(594+240*h)*q*q
                                  -(1204+528*h)*q**3+(112+16*h)*q*t*t
                                  +s*(-24*q+128*q*q)*t)
                actual = F(sum(a*b for a, b in zip(columns[i], columns[j])), p**4)
                assert actual == gt + correction, (p, left, right)
                checks += 1
    caps = []
    for k, cap in ((20, F(30397, 250)), (36, F(15166, 125))):
        q, r = F(1, 2**k), F(1, 2**(k//2))
        z4 = (1-q)*(1-3*q)*(1-7*q)
        c2 = (920+4012*r+48641*q+3008*q*q+320*q**3)/(1-q)
        margin = cap*cap-16*c2/z4
        assert margin > 0
        caps.append(dict(threshold=2**k, cap=str(cap), squared_margin=str(margin)))
        elementary = 516+(500+3724*r+48641*q+96*q*q)/(1-q)
        assert 128**2 > 16*elementary/z4
    return dict(gram_identities=checks, caps=caps)


def triangles():
    edges = [(i, j) for i in range(3) for j in range(3) if i != j]
    counts = {}
    for mask in range(64):
        chosen = [e for k, e in enumerate(edges) if mask >> k & 1]
        if not chosen:
            continue
        left, right = {e[0] for e in chosen}, {e[1] for e in chosen}
        if min(len(left), len(right)) == 1:
            continue
        matching = max(k for k in range(1, 4) if any(
            len({e[0] for e in sub}) == len({e[1] for e in sub}) == k
            for sub in combinations(chosen, k)))
        key = (len(left), len(right), matching, len(chosen) == 6)
        counts[key] = counts.get(key, 0) + 1
    expected = {(2, 2, 2, False): 15, (2, 3, 2, False): 9,
                (3, 2, 2, False): 9, (3, 3, 2, False): 3,
                (3, 3, 3, False): 14, (3, 3, 3, True): 1}
    assert counts == expected
    for k, cap in ((30, F('140.004')), (32, F('140.002'))):
        q, r = F(1, 2**k), F(1, 2**(k//2))
        new = 6+102/(1-q)+(32+112*r)/(1-q*q)
        assert new < cap < 6+408/(1-q*q)
    # Independent rational upper bounds for sqrt(3) and sqrt(7).
    kappa = (F('1.732051')+F('2.645752'))/2
    assert F('1.732051')**2 > 3 and F('2.645752')**2 > 7
    q, r = F(1, 2**30), F(1, 2**15)
    e = 102/(1-q)+(32+112*r)/(1-q*q)
    native_pair = 2304+2*kappa*(1+5*r)*(1+e)+r*(12+14*e+e*e)
    assert native_pair < 2897
    return {str(k): v for k, v in sorted(counts.items())}


def upper_collisions():
    vertices = list(product(range(6), range(6), range(2)))
    c = lambda x: (x + (2 if x % 2 == 0 else -2)) % 6
    def edge(x, y):
        return (all(y[i] in ((x[i]-1) % 6, (x[i]+1) % 6, c(x[i])) for i in (0, 1))
                and any(y[i] == c(x[i]) for i in (0, 1)))
    assert sum(edge(x, y) for x in vertices for y in vertices) == 720
    result = {}
    for name, half, reflect, expected in (
        ('chamber', [x for x in vertices if x[0] < 3],
         lambda x: (5-x[0], x[1], x[2]), (168, 54583296, 2752512)),
        ('layer', [x for x in vertices if x[2] == 0],
         lambda x: (x[0], x[1], 1-x[2]), (324, 55738368, 39813120))):
        n = len(half)
        A = [[int(edge(x,y))-int(edge(y,x)) for y in half] for x in half]
        D = [[int(edge(x,reflect(y)))-int(edge(reflect(y),x)) for y in half] for x in half]
        assert all(A[i][j] == -A[j][i] and D[i][j] == -D[j][i]
                   for i in range(n) for j in range(n))
        adj = [{j for j in range(n) if A[i][j]} for i in range(n)]
        nbr = [{j for j in range(n) if D[j][i]} for i in range(n)]
        count = old = filtered = 0
        for i, j in product(range(n), repeat=2):
            compatible = (all(A[k][j]*D[k][i] != -1 for k in range(n))
                          and all(A[i][k]*D[j][k] != -1 for k in range(n)))
            weight = 2**(len(nbr[i])-(j in nbr[i])+len(adj[i] & nbr[j]))
            count += compatible
            old += weight
            filtered += compatible*weight
        assert (count, old, filtered) == expected
        result[name] = dict(pins=n*n, compatible=count, old_weight=old, filtered_weight=filtered)
    return result


def polynomial_checks():
    def trim(f):
        while len(f) > 1 and not f[-1]:
            f.pop()
        return f
    def rem(f, g, p):
        f = list(f)
        while len(f) >= len(g) and any(f):
            k, a = len(f)-len(g), f[-1]*pow(g[-1], -1, p) % p
            for i, b in enumerate(g):
                f[i+k] = (f[i+k]-a*b) % p
            trim(f)
        return f
    def gcd(f, g, p):
        f, g = trim(list(f)), trim(list(g))
        while any(g):
            f, g = g, rem(f, g, p)
        return trim(f)
    def squarefree(f, p):
        return len(gcd(f, [i*f[i] % p for i in range(1, len(f))], p)) == 1
    def evaluate(f, t, p):
        return sum(a*pow(t, k, p) for k, a in enumerate(f)) % p
    def resultant_character(g, f, p):
        cols = [rem([0]*k+list(f), g, p) for k in range(3)]
        a = [[(col[i] if i < len(col) else 0) for col in cols] for i in range(3)]
        det = (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
               -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
               +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
        return character(det, p)
    records = []
    for p in (3, 5):
        sets = {d: [f+(1,) for f in product(range(p), repeat=d)
                    if squarefree(f+(1,), p)] for d in (1, 2, 3)}
        cubics = sets[3]
        columns = {d: [[resultant_character(g, f, p) for f in sets[d]] for g in cubics]
                   for d in (1, 2, 3)}
        C, V, E = [], [], []
        for g in cubics:
            roots = [a for a in range(p) if evaluate(g, a, p) == 0]
            C.append([int(a in roots) for a in range(p)])
            vv, ee = [], []
            for a in range(p):
                # Synthetic division g=(X-a)h at a root, coefficients ascending.
                h = [(g[1]+a*(g[2]+a)) % p, (g[2]+a) % p, 1]
                row = [character(evaluate(h, t, p), p) if a in roots else 0 for t in range(p)]
                vv.extend(row); ee.append(row[a])
            V.append(vv); E.append(ee)
        dot = lambda x,y: sum(a*b for a,b in zip(x,y))
        for i, g in enumerate(cubics):
            for j in range(i, len(cubics)):
                grams = {d: dot(columns[d][i], columns[d][j]) for d in (1, 2, 3)}
                L = grams[1]+1
                T = dot(C[i], C[j])+dot(V[i], V[j])
                rhs = (p**3*(i == j)+(sum(C[i])+sum(C[j])-1)*L-grams[2]
                       -(p+1)*T+dot(E[i], E[j]))
                assert grams[3] == rhs, (p, g, cubics[j])
        records.append(dict(p=p, squarefree_cubics=len(cubics),
                            gram_entries=len(cubics)*(len(cubics)+1)//2))
    return records


def run():
    return dict(status='PASS_INDEPENDENT_LOCAL_IDENTITIES', rectangle=rectangle(),
                triangle=triangles(), upper_collisions=upper_collisions(),
                cubic_resultant=polynomial_checks(),
                scope='Exact finite algebra and endpoint majorants; uniform analytic proofs are in the paper.')


if __name__ == '__main__':
    import json
    print(json.dumps(run(), indent=2))
