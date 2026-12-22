"""The (F7) actual-marginal repair and the joint-star refinement for merge records."""

from fractions import Fraction as F
from interval import Iv, minimum
import graph_counts as G


def repair(rec, p, spectra):
    n = rec["n"]
    old, new = [tuple(map(tuple, rec[k])) for k in ("old", "new")]
    data = {}
    for name, edges in [("old", old), ("new", new)]:
        data[name] = dict(
            full=G.counts(2 * n, edges, (), p),
            conditional=[G.counts(2 * n, edges, tuple(range(n * t, n * (t + 1))), p) for t in (0, 1)],
            correlation=G.correlation(2 * n, edges, range(n), range(n, 2 * n), p),
        )
    of, nf = [data[k]["full"] for k in ("old", "new")]
    logs = []
    for oc, nc in zip(data["old"]["conditional"], data["new"]["conditional"]):
        logs += [
            oc["upper"] + nc["lower"] + nf["upper"] + of["lower"],
            nc["upper"] + oc["lower"] + of["upper"] + nf["lower"],
        ]
    U = G.largest(logs).exp() - 1
    assert U.lt(1)
    half = G.counts(n, tuple(map(tuple, rec["half_edges"])), (), p)
    lower = G.largest([nc["lower"] + half["lower"] + nf["upper"] for nc in data["new"]["conditional"]])
    K = (2 ** rec["new_cross"] * (2 * half["upper"] + nf["lower"] + 2 * lower).exp()).sqrt()
    rho = data["new"]["correlation"]["correlation"]
    Fs = U * (1 + K / (1 - rho))
    assert (2 * Fs).lt(1)
    # Exact additive-repair cancellation; both L2 marginal errors are <=U.
    repaired = (rho * (1 + 2 * Fs) + U * U) / (1 - U)
    name = {"LE": "EL22", "EL": "EL22", "EF": "FE22"}.get(rec["kind"], rec["kind"] + "22")
    spectral = spectra[name]
    r = 1 / Iv.of(p).sqrt()
    old_lower = G.largest(
        [oc["lower"] + half["lower"] + of["upper"] for oc in data["old"]["conditional"]]
    )
    spectral_old = old_lower.exp() * (spectral["g"] * r + spectral["positive_B"] * r * r)
    oldrho = minimum((spectral_old, data["old"]["correlation"]["correlation"]))
    assert G.largest([oldrho, repaired]).lt(F(1, 2))
    return dict(
        record=rec["record"],
        kind=rec["kind"],
        threshold=p,
        data=data,
        marginal_defect=U,
        conditional_L2_infinity=K,
        multiplier_sup=Fs,
        repaired_correlation=repaired,
        old_marginal_lower_log=old_lower,
        old_correlation=oldrho,
        spectral=spectral,
        coefficient=(oldrho + repaired) / r,
    )


def matching_two(edges):
    return any(u != x and v != y for u, v in edges for x, y in edges)


def profile(rec):
    n = rec["n"]
    half = tuple(map(tuple, rec["half_edges"]))
    assert n == 18 and max(map(len, G.adjacency(n, half))) <= 4
    cross = [(u, v - n) for u, v in rec["new"] if u < n <= v]
    assert len(cross) == rec["new_cross"]
    assert len(cross) in (6, 12)
    out = dict(single=0, two_star=0, nonstar=0)
    for mask in range(1, 1 << len(cross)):
        edges = [cross[i] for i in range(len(cross)) if mask >> i & 1]
        if len(edges) == 1:
            out["single"] += 1
        elif not matching_two(edges):
            assert len(edges) == 2
            out["two_star"] += 1
        else:
            # Every available 2x2 rectangle is missing at least one edge.
            # Its perfect-matching kernel therefore has norm <=1/p.
            witness = next(((u, v, x, y) for u, v in edges for x, y in edges if u != x and v != y), None)
            assert witness is not None
            u, v, x, y = witness
            assert not ({(u, v), (u, y), (x, v), (x, y)} <= set(cross))
            out["nonstar"] += 1
    assert sum(out.values()) == 2 ** len(cross) - 1
    assert (out["single"], out["two_star"], out["nonstar"]) in ((6, 4, 53), (12, 6, 4077))
    return out


def separate_stars(rec, p, old):
    prof = profile(rec)
    n = rec["n"]
    r = 1 / Iv.of(p).sqrt()
    q = r * r
    den = 1 - G.error(4, n - 1, r)
    assert den.gt(0)
    kappa = 256 / (den * den)
    nonstar = prof["nonstar"] * kappa
    collision = Iv.of(2 ** rec["new_cross"] * n * n)
    raw = (prof["single"] + prof["two_star"] * (2 / (1 - q)).sqrt()) * r
    raw += (nonstar + collision) * q
    zlo = 1 - (prof["two_star"] + nonstar + collision) * q
    assert zlo.gt(0)
    half = G.counts(n, tuple(map(tuple, rec["half_edges"])), (), p)
    new = old["data"]["new"]
    lower = G.largest([v["lower"] + half["lower"] + new["full"]["upper"] for v in new["conditional"]])
    xi = raw / zlo
    rho = lower.exp() * (xi + xi * xi)
    rho = minimum((rho, new["correlation"]["correlation"]))
    U, Fs = old["marginal_defect"], old["multiplier_sup"]
    repaired = (rho * (1 + 2 * Fs) + U * U) / (1 - U)
    assert repaired.lt(F(1, 2))
    coefficient = (old["old_correlation"] + repaired) / r
    assert coefficient.hi <= old["coefficient"].hi
    return dict(
        record=rec["record"],
        threshold=p,
        profile=prof,
        conditional_density=kappa,
        nonstar_coefficient=nonstar,
        collision_coefficient=collision,
        raw_norm=raw,
        normalizer_lower=zlo,
        marginal_lower_log=lower,
        new_correlation=rho,
        repaired_correlation=repaired,
        coefficient=coefficient,
        original=old,
    )


def components(rec):
    n = rec["n"]
    adj = [set() for _ in range(2 * n)]
    for u, v in rec["new"]:
        if u < n <= v:
            adj[u].add(v)
            adj[v].add(u)
    unseen = {i for i, a in enumerate(adj) if a}
    parts = []
    while unseen:
        seed = min(unseen)
        seen = {seed}
        todo = [seed]
        while todo:
            u = todo.pop()
            for v in adj[u] - seen:
                seen.add(v)
                todo.append(v)
        unseen -= seen
        parts.append((len(seen), sum(len(adj[i]) for i in seen) // 2))
    assert sorted(parts) in ([(4, 3)] * 2, [(3, 2)] * 6)
    left = sum(len(adj[i]) == 2 for i in range(n))
    right = sum(len(adj[i]) == 2 for i in range(n, 2 * n))
    return dict(parts=sorted(parts), left=left, right=right)


def frame(rec, p):
    n = rec["n"]
    adj = G.adjacency(n, tuple(map(tuple, rec["half_edges"])))
    degrees = list(map(len, adj))
    d = max(degrees)
    assert d <= 4
    r = 1 / Iv.of(p).sqrt()
    q = r * r
    omega = 2**d * (F(d, 2) * r + n * q)
    assert omega.lt(F(1, 2)) and G.error(d + 1, 2 * n, r).lt(1)
    hp = (1 + omega) / (1 - omega) ** 2
    E = [
        [
            Iv.of(0)
            if i == j
            else hp
            * Iv.of(2 ** (degrees[i] + degrees[j] - (2 if j in adj[i] else 0))).sqrt()
            * (r + q if j in adj[i] else q)
            for j in range(n)
        ]
        for i in range(n)
    ]
    e = G.largest([sum(row, Iv.of(0)) for row in E])
    assert e.lt(F(1, 4))
    eta = e * e / (1 - e)
    return dict(omega=omega, influence_row=e, remainder=eta, gram=1 + e + (n - 1) * eta)


def joint_stars(rec, p, old):
    previous = separate_stars(rec, p, old)
    parts = components(rec)
    fr = frame(rec, p)
    gamma = fr["gram"]
    r = 1 / Iv.of(p).sqrt()
    q = r * r
    normD = (1 + Iv.of(5).sqrt()) / 2 if len(parts["parts"]) == 2 else Iv.of(2).sqrt()
    coefficient = gamma * normD
    coefficient += (2 * gamma * parts["left"] / (1 - q)).sqrt()
    coefficient += (2 * gamma * parts["right"] / (1 - q)).sqrt()
    remainder = (previous["nonstar_coefficient"] + previous["collision_coefficient"]) * q
    xi = (coefficient * r + remainder) / previous["normalizer_lower"]
    defect = remainder / previous["normalizer_lower"]
    lower = previous["marginal_lower_log"]
    rho = lower.exp() * (xi + defect * defect)
    rho = minimum((rho, previous["new_correlation"]))
    # Both star marginal images are constant. Only the remainder contributes.
    target2 = lower.exp() * (old["spectral"]["positive_B"].sqrt() * r + defect) ** 2
    target2 = minimum((target2, old["marginal_defect"] ** 2))
    repaired = (rho * (1 + 2 * old["multiplier_sup"]) + target2) / (1 - old["marginal_defect"])
    assert repaired.lt(F(1, 2))
    cap = (old["old_correlation"] + repaired) / r
    assert cap.hi <= previous["coefficient"].hi
    return dict(
        record=rec["record"],
        threshold=p,
        components=parts,
        frame=fr,
        singleton_matrix_norm=normD,
        star_coefficient=coefficient,
        marginal_defect=defect,
        target_l2_squared=target2,
        new_correlation=rho,
        repaired_correlation=repaired,
        coefficient=cap,
        previous=previous,
    )
