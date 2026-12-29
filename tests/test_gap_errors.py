"""Uniform lower bound on both predicted corner errors taken together.

For every assignment of edges, append a variable H >= |E_i|, where E
lists both coordinates of both prediction errors. At a vertex with H>0
and m free edge parameters, m+1 independent prediction constraints are
tight. Their indices must be distinct, so m <= 3. Solve by integer
determinants, merging all endpoint choices at each fixed coordinate.
See test_gap_ratio.py for the complete H=0 check.
"""

import runpy
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

gap = runpy.run_path(str(Path(__file__).with_name("test_full_support_gap.py")))
V, D, J = gap["V"], gap["D"], gap["J"]
sub, point, corners = gap["sub"], gap["point"], gap["corners"]


def errors(u, b, p, q):
    p0, q0 = corners(u, b)
    return sub(p, p0) + sub(q, q0)


def det(a):
    if len(a) == 1:
        return a[0][0]
    if len(a) == 2:
        (x, y), (z, w) = a
        return x*w - y*z
    (x, y, z), (u, v, w), (h, k, l) = a
    return x*(v*l-w*k) + y*(w*h-u*l) + z*(u*k-v*h)


def ties(n):
    for indices in combinations(range(4), n + 1):
        for signs in product((-1, 1), repeat=n):
            yield indices[0], tuple(zip(indices[1:], signs))


def candidates(e, shifts, patterns):
    if not shifts:
        if max(map(abs, e)):
            yield (), 1, max(map(abs, e))
        return
    # Eliminate H by equating all active entries to plus or minus
    # the first one. The absolute value recovers H at the end.
    for first, others in patterns:
        rhs = [s*e[first] - e[i] for i, s in others]
        cols = [[d[i] - s*d[first] for i, s in others] for d in shifts]
        z = det(cols)
        if not z:
            continue
        nums = []
        for i in range(len(cols)):
            x = det(cols[:i] + [rhs] + cols[i+1:])
            if x*z <= 0 or abs(x) >= abs(z):
                break  # a fixed endpoint is handled on its smaller face
            nums.append(x)
        else:
            if z < 0:
                nums, z = [-x for x in nums], -z
            values = [z*v + sum(x*d[i] for x, d in zip(nums, shifts))
                      for i, v in enumerate(e)]
            h = abs(values[first])
            if h and max(map(abs, values)) == h:
                yield nums, z, h


def maximum():
    best, witness = F(0), None
    for m in range(4):
        patterns = list(ties(m))
        for free in combinations(range(4), m):
            for edges in product(J if 0 in free else range(2, 6), *([range(9)]*3)):
                e = errors(*(V[i] for i in edges))
                shifts = [errors(*(D[i] if j == k else (0, 0)
                                   for j, i in enumerate(edges))) for k in free]
                for nums, z, h in candidates(e, shifts, patterns):
                    t = [0]*4
                    for k, x in zip(free, nums):
                        t[k] = x
                    i, j = edges[:2]
                    length = max(abs(z*(V[i][a] - V[j][a]) + t[0]*D[i][a] - t[1]*D[j][a])
                                 for a in range(2))
                    if length * best.denominator > h * best.numerator:
                        best = F(length, h)
                        witness = edges, tuple(F(x, z) for x in t)
    return best, witness

def test_corner_errors():
    # The only remaining epigraph vertices have H=0. Those have U=B
    # by test_relative_midpoint_defect, since exact corners give both
    # the diagonal relation and zero midpoint difference.
    optimum, (edges, t) = maximum()
    assert optimum == F(7855, 88)
    assert edges == (4, 0, 7, 5)
    assert t == (F(201, 1036), 0, F(173, 1036), F(471, 1036))
    u, base, p, q = (point(i, v) for i, v in zip(edges, t))
    assert len({u, base, p, q}) == 4
    h = F(66, 259)
    assert errors(u, base, p, q) == (-h, -h, h, h)
    assert max(map(abs, sub(u, base))) == optimum * h
    assert 1 + 2*optimum < 180


def test_complement_certificate():
    # Exact inverse and bounds used in the continuous arc argument.
    edges = (5, 5, 7, 6)
    t = tuple(F(n, 33809) for n in (32431, 2857, 25947, 30740))
    assert errors(*(point(i, s) for i, s in zip(edges, t))) == (0,)*4
    cols = [errors(*(D[i] if j == k else (0, 0)
                     for j, i in enumerate(edges))) for k in range(4)]
    inverse = (
        (-351, -65, 1086, -8326),
        (-7884, -1460, 987, -7567),
        (7566, -6112, -870, 6670),
        (7830, 1450, -8622, -1516),
    )
    for i, row in enumerate(inverse):
        for j, column in enumerate(cols):
            assert sum(x*y for x, y in zip(row, column)) == 202854 * (i == j)
    radius = [F(4, 5) * F(sum(map(abs, row)), 202854) for row in inverse]
    assert all(e < min(s, 1-s) for e, s in zip(radius, t))
    assert 24*(t[0] - radius[0] - t[1] - radius[1]) - F(2, 5) > 17
    assert F(65, 360) < F(1, 5)
