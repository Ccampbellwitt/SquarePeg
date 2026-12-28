"""Exact minima for the two sweeps on the nine-sided support-gap polygon.

For each choice of U, B, P, Q edges, write x and y for the parameters of
P and Q. Eliminating a and b gives Q+iP=B+iU, which determines the two
remaining edge parameters as affine functions of x,y. All constraints are
closed half-planes and the objective is affine. Every nonempty parameter
polygon is bounded and has an optimum at a vertex, even for a segment or
single point. We enumerate all intersections of independent boundary lines.
"""

import runpy
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

gap = runpy.run_path(str(Path(__file__).with_name("test_full_support_gap.py")))
V, D, J = gap["V"], gap["D"], gap["J"]
UPPER, LOWER = gap["UPPER"], gap["LOWER"]
add, sub, scale = gap["add"], gap["sub"], gap["scale"]
point, turn, det = gap["point"], gap["turn"], gap["det"]
corners = gap["corners"]


def half_planes(indices):
    i, f, j, k = indices
    first, second = turn(D[i]), D[f]
    den = det(first, second)
    assert den
    size = abs(den)
    sign = 1 if den > 0 else -1

    def values(x, y):
        # Use homogeneous numerators with common denominator size > 0.
        p, q = point(j, x), point(k, y)
        rhs = sub(add(q, turn(p)), add(V[f], turn(V[i])))
        t = sign * det(rhs, second)
        v = sign * det(first, rhs)
        u = add(scale(size, V[i]), scale(t, D[i]))
        base = add(scale(size, V[f]), scale(v, D[f]))
        p0, q0 = corners(u, base)
        a = p0[0] - size * p[0]
        b = size * p[1] - p0[1]
        assert add(q0, (b, a)) == scale(size, q)
        s, d = u[0] - base[0], base[1] - u[1]
        return (
            t, size - t, v, size - v, size * x, size * (1 - x),
            size * y, size * (1 - y), a, b, s, d, b - a,
        )

    # Each row encodes c + l*x + r*y >= 0.
    samples = zip(values(0, 0), values(1, 0), values(0, 1))
    rows = tuple((c, u - c, v - c) for c, u, v in samples)
    return rows, size


def vertices(rows):
    # No division or rounding in the feasibility test.
    for (c, l, r), (g, h, k) in combinations(rows, 2):
        z = l * k - h * r
        if not z:
            continue
        x, y = g * r - c * k, h * c - g * l
        if z < 0:
            x, y, z = -x, -y, -z
        if all(c * z + l * x + r * y >= 0 for c, l, r in rows):
            yield x, y, z


def minima(path):
    best = {}
    for edges in product(J, path, range(len(V)), range(len(V))):
        rows, size = half_planes(edges)
        opposite_d = tuple(-n for n in rows[11])
        cases = {
            "unrestricted": rows[:10],
            "s,d >= 0": rows[:12],
            "b >= a": rows[:10] + rows[12:],
            "s,d >= 0, b >= a": rows,
            "s >= 0, d = 0": rows[:12] + (opposite_d,),
            "s >= 0, d = 0, b >= a": rows + (opposite_d,),
        }
        for name, constraints in cases.items():
            for x, y, z in vertices(constraints):
                def value(i):
                    c, l, r = rows[i]
                    return F(c * z + l * x + r * y, z * size)

                params = tuple(value(i) for i in (0, 2, 4, 6))
                a, b, s, d = (value(i) for i in (8, 9, 10, 11))
                witness = (a + b, edges, params, (a, b, s, d))
                if name not in best or witness < best[name]:
                    best[name] = witness
    return best


def check_witness(path, record):
    r, edges, params, (a, b, s, d) = record
    i, f, j, k = edges
    assert i in J and f in path and 0 <= j < len(V) and 0 <= k < len(V)
    assert all(0 <= t <= 1 for t in params)
    u, base, p, q = (point(edge, t) for edge, t in zip(edges, params))
    assert len({u, base, p, q}) == 4
    p0, q0 = corners(u, base)
    assert p == add(p0, (-a, b)) and q == add(q0, (b, a))
    assert a + b == r and 0 <= a <= b
    assert s == u[0] - base[0] > 0
    assert d == base[1] - u[1] >= 0


def test_sharp_overhang_minima():
    assert len(J) * (len(UPPER) + len(LOWER)) * len(V)**2 == 972
    horizontal = {
        UPPER: (
            F(3198, 1345), (4, 8, 7, 5),
            (F(3, 5), F(574, 1345), F(197, 1345), F(822, 1345)),
            (0, F(3198, 1345), F(27798, 1345), 0),
        ),
        LOWER: (
            F(244, 121), (2, 0, 7, 4),
            (F(281, 363), F(266, 605), 1, F(217, 363)),
            (F(120, 121), F(124, 121), F(158, 11), 0),
        ),
    }
    for path, edge, endpoint in ((UPPER, 8, 1), (LOWER, 0, 0)):
        # The optimal moving base is the shared starting vertex V0.
        free = (
            F(33, 85), (4, edge, 7, 5),
            (F(151, 680), endpoint, F(91, 680), F(321, 680)),
            (0, F(33, 85), F(15639, 680), F(771, 136)),
        )
        check_witness(path, free)
        check_witness(path, horizontal[path])
        assert minima(path) == {
            "unrestricted": free,
            "s,d >= 0": free,
            "b >= a": free,
            "s,d >= 0, b >= a": free,
            "s >= 0, d = 0": horizontal[path],
            "s >= 0, d = 0, b >= a": horizontal[path],
        }


if __name__ == "__main__":
    test_sharp_overhang_minima()
    print("Verified sharp minima on both paths and their horizontal slices.")
