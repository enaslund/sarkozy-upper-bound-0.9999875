"""The physical dense halves, query projections and signed softenings."""

from fractions import Fraction
from itertools import product


def rotate(u):
    return (u + (2 if u % 2 == 0 else -2)) % 6


def geometry(kind):
    chambers = (
        list(product(range(6), range(3)))
        if kind == "LE"
        else list(product(range(3), range(6)))
    )
    index = {vertex: i for i, vertex in enumerate(chambers)}
    slots = range(len(chambers))

    def edge(x, y):
        if kind == "LE":
            return y[0] == rotate(x[0]) and y[1] != x[1]
        return y[1] == rotate(x[1]) and y[0] != x[0]

    old = [[int(edge(x, y)) - int(edge(y, x)) for y in chambers] for x in chambers]
    half = {(i, j) for i, j in product(slots, repeat=2) if old[i][j] == 1}
    matchings = ((0, 1, 1, 2, 2, 0), (0, 0, 1, 1, 2, 2))

    def required(matching, group, twelve):
        def emit(u, v):
            if kind == "LE":
                return index[u, int(matching[v] == group)]
            return index[int(matching[u] == group), v]

        return {
            (emit(u, v), emit(rotate(u), rotate(v)))
            for u in ((0, 5) if twelve else (0,))
            for v in range(6)
        }

    def soften(pairs, beta, other):
        missing = {(i, j) for i, j in pairs if not old[i][j]}
        rows, columns = {i for i, _ in missing}, {j for _, j in missing}
        assert all(old[i][j] >= 0 for i, j in pairs)
        return [
            [
                1
                if (i, j) in pairs
                else old[i][j]
                * (
                    beta
                    if i in rows or j in columns
                    else other
                    if i in columns or j in rows
                    else 1
                )
                for j in slots
            ]
            for i in slots
        ]

    def support(matrix):
        return {(i, j) for i, j in product(slots, repeat=2) if matrix[i][j]}

    old_pairs = support(old)
    assert len(old_pairs) == 72 and all(i != j for i, j in old_pairs)
    if kind == "LE":
        six = required(matchings[0], 0, False)
        twelve = required(matchings[0], 0, True)
        for matching, group in product(matchings, range(3)):
            assert required(matching, group, False) == six
            assert required(matching, group, True) == twelve
        assert len(six - old_pairs) == 1 and len(twelve - old_pairs) == 2
        components = [soften(six, b, 1) for b in (0, Fraction(1, 5), Fraction(2, 5), 1)]
        mask = old_pairs | twelve
        assert [len(support(mat)) for mat in components] == [67, 73, 73, 73]
        assert all(support(mat) <= mask for mat in components)
    else:
        # G01L is the extraction representative. G02L has the same array.
        twelve = required(matchings[0], 1, True)
        assert required(matchings[0], 2, True) == twelve
        components = [soften(twelve, Fraction(7, 10), Fraction(2, 5))]
        mask = support(components[0])
        assert len(mask) == 78
        # G12L is obtained by exchanging the halves and negating field labels.
        permutation = [index[(e, (0, 1, 4, 5, 2, 3)[u])] for e, u in chambers]
        second = soften(
            required(matchings[1], 2, True), Fraction(7, 10), Fraction(2, 5)
        )
        for i, j in product(slots, repeat=2):
            assert old[permutation[i]][permutation[j]] == -old[i][j]
            assert second[permutation[i]][permutation[j]] == components[0][j][i]
    assert all(i != j for i, j in mask)
    assert mask != {(j, i) for i, j in mask}
    return half, old, components, (old_pairs, mask)
