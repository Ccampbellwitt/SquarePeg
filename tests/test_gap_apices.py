"""Exact pivot obstruction and a successful change of frame on one hexagon.

All edge parameters run in the listed vertex order. The two probe paths
are traversed along E2,E3 in the pivot frame, then along reversed E4,E3
in the tilted frame. The tilted frame is a direct similarity, so corner
equations can be checked in the original plane.
"""

from fractions import Fraction as F
from itertools import combinations, product


V = ((0, 0), (12, -90), (30, -20), (15, -6), (30, 3), (12, 90))
E = tuple(zip(V, V[1:] + V[:1]))


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(t, x):
    return t * x[0], t * x[1]


def turn(x):
    return -x[1], x[0]


def det(x, y):
    return x[0]*y[1] - x[1]*y[0]


D = tuple(sub(b, a) for a, b in E)


def point(i, t):
    return add(V[i], scale(t, D[i]))


def contains_strictly(z):
    w = 0
    for (a, b), d in zip(E, D):
        s = det(d, sub(z, a))
        assert s or any(not min(x, y) <= u <= max(x, y)
                        for u, x, y in zip(z, a, b))
        if a[1] <= z[1] < b[1] and s > 0:
            w += 1
        if b[1] <= z[1] < a[1] and s < 0:
            w -= 1
    return w == 1


def crossings(base, edges, sign):
    # Check all P hits, including the ones with Q outside. A sole
    # transverse hit with Q inside gives a unit relative jump up to sign
    # if the two endpoint readings avoid the closed first quadrant.
    result = {}
    for i, j in product(edges, range(6)):
        vel = scale(sign, turn(D[i]))
        init = add(base, scale(sign, turn(sub(V[i], base))))
        rhs = sub(V[j], init)
        den = det(vel, D[j])
        assert den
        t = F(det(rhs, D[j]), den)
        u = F(det(rhs, vel), den)
        if 0 <= t <= 1 and 0 <= u <= 1:
            assert 0 < t < 1 and 0 < u < 1
            mark = point(i, t)
            p = point(j, u)
            assert p == add(base, scale(sign, turn(sub(mark, base))))
            q = add(mark, sub(p, base))
            result[i, j] = t, u, contains_strictly(q), det(D[j], vel)
    return result


def test_simple_and_sole_support_gap():
    def apart(i, j):
        sides = [det(D[i], sub(z, V[i])) for z in E[j]]
        return min(sides) > 0 or max(sides) < 0

    for i, j in combinations(range(6), 2):
        if j == i + 1 or (i, j) == (0, 5):
            assert det(D[i], D[j])
        else:
            assert apart(i, j) or apart(j, i)
    assert sum(det(a, b) for a, b in E) > 0
    hull = [(0, 1), (1, 2), (2, 4), (4, 5), (5, 0)]
    for i, j in hull:
        assert all(det(sub(V[j], V[i]), sub(z, V[i])) > 0
                   for k, z in enumerate(V) if k not in (i, j))
    assert [i for i, (x, _) in enumerate(V) if x == 0] == [0]
    assert [i for i, (x, _) in enumerate(V) if x == 30] == [2, 4]


def test_pivot_jump_and_cap_obstruction():
    # At V2, Q.x > 30 for sign + and P.x < 0 for sign -.
    # At V4 the opposite exclusions hold.
    assert V[2][1] < 0 < V[4][1]
    assert crossings(V[0], (2, 3), 1) == {
        (3, 5): (F(4, 11), F(17, 22), True, -990)
    }
    assert crossings(V[0], (2, 3), -1) == {}
    # The apex wedge inequalities extend to every edge by affinity.
    # Two marks of cap depth < eta must be less than eta apart in x.
    for sign, right in ((1, F(18, 87)), (-1, F(18, 70))):
        left = F(12, 90)
        assert left + right < 1
        for x, y in V:
            h = 90 - sign*y
            assert -left*h <= x-12 <= right*h


def test_nonpivot_extended_arcs():
    def frame(z):
        x, y = z
        return -x + 6*y + 552, -6*x - y

    anchor = point(1, F(19, 20))
    marks = [frame(v) for v in (V[5], V[4], V[3])]
    bases = [frame(v) for v in (anchor, V[1], point(0, F(1, 2)))]
    width, high, eta = 1080, 18, 110
    assert all(0 <= x <= width and y <= high for x, y in map(frame, V))
    assert marks[0][0] == width
    assert marks[0][1] == -162 < min(y for _, y in bases) == -F(1511, 10)
    assert min(x for x, _ in marks) - max(x for x, _ in bases) == F(1191, 10) > eta
    assert marks[-1][1] + eta > high and bases[-1][1] + eta > high
    # At the start Q is beyond the right support, at the end above
    # the top support. Thus both endpoints avoid the closed quadrant.
    assert crossings(anchor, (4, 3), 1) == {
        (3, 0): (F(494, 525), F(137, 525), True, -630)
    }
    b, u = F(94119, 100994), F(35138, 50497)
    assert 0 < b < F(19, 20) and 0 < u < 1
    base, mark = point(1, b), point(3, u)
    step = turn(sub(mark, base))
    p, q = add(base, step), add(mark, step)
    assert p == point(0, F(31535, 100994))
    assert q == point(0, F(1725, 50497))
    assert len({base, mark, p, q}) == 4
