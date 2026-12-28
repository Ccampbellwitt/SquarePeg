"""Exact rational two-sided support sweep. Edge i goes from V_i to V_(i+1)."""

from fractions import Fraction as F
from itertools import combinations, product


V = ((0, 0), (25, -35), (30, -27), (24, -12), (21, -9),
     (30, 6), (28, 30), (5, 27), (10, 0))
EDGES = tuple(zip(V, V[1:] + V[:1]))
J = (2, 3, 4)
K = (5, 6, 7, 8, 0, 1)
UPPER = (8, 7, 6)
LOWER = (0,)


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def scale(t, p):
    return t * p[0], t * p[1]


def turn(p):
    return -p[1], p[0]


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


D = tuple(sub(b, a) for a, b in EDGES)


def point(i, s):
    return add(V[i], scale(s, D[i]))


def on_edge(z, i):
    return det(D[i], sub(z, V[i])) == 0 and all(
        min(a, b) <= value <= max(a, b)
        for value, a, b in zip(z, *EDGES[i])
    )


def winding(z):
    ans = 0
    for i, (a, b) in enumerate(EDGES):
        assert not on_edge(z, i)
        side = det(D[i], sub(z, a))
        if a[1] <= z[1] < b[1] and side > 0:
            ans += 1
        if b[1] <= z[1] < a[1] and side < 0:
            ans -= 1
    return ans


def corners(u, b):
    step = turn(sub(u, b))
    return add(b, step), add(u, step)


def test_pocket():
    def apart(i, j):
        return all(det(D[i], sub(z, V[i])) > 0 for z in EDGES[j]) or all(
            det(D[i], sub(z, V[i])) < 0 for z in EDGES[j]
        )

    assert sum(det(a, b) for a, b in EDGES) > 0
    for i, j in combinations(range(len(V)), 2):
        if j == i + 1 or (i, j) == (0, len(V) - 1):
            assert det(D[i], D[j])
        else:
            assert apart(i, j) or apart(j, i)
    assert [i for i, (x, _) in enumerate(V) if x <= 0] == [0]
    assert [i for i, (x, _) in enumerate(V) if x >= 30] == [2, 5]
    assert V[0] == (0, 0) and V[2][0] == V[5][0] == 30
    assert [i for i, (_, y) in enumerate(V) if y <= -35] == [1]
    assert [i for i, (_, y) in enumerate(V) if y >= 30] == [6]


def initial_contacts(sign):
    # Test iU for the original probe (positive imaginary ray), and -iU
    # for the reversed probe (positive real ray). In either case U plus
    # this rotated vector must be strictly inside at a contributing hit.
    hits = {}
    for i, j in product(J, range(len(V))):
        step = scale(sign, turn(D[i]))
        rhs = sub(V[j], scale(sign, turn(V[i])))
        den = det(step, D[j])
        if not den:
            assert det(rhs, D[j]) != 0
            continue
        s = F(det(rhs, D[j]), den)
        t = F(det(rhs, step), den)
        if 0 <= s <= 1 and 0 <= t <= 1:
            assert 0 < s < 1 and 0 < t < 1
            u = point(i, s)
            r = scale(sign, turn(u))
            assert r == point(j, t)
            hits[i, j] = s, t, winding(add(u, r)), det(D[j], step)
    return hits


def all_squares():
    # P,Q are affine functions of the two base parameters. Each hypothesized
    # pair of target edges imposes two exact linear equations. Degenerate
    # systems are checked for inconsistency before being discarded.
    result = {}
    for i, f, j, k in product(J, K, range(len(V)), range(len(V))):
        p0, q0 = corners(V[i], V[f])
        ps, qs = corners(D[i], (0, 0))
        pt, qt = corners((0, 0), D[f])
        a = det(D[j], ps), det(D[j], pt)
        b = det(D[k], qs), det(D[k], qt)
        c = det(D[j], sub(V[j], p0))
        d = det(D[k], sub(V[k], q0))
        den = det(a, b)
        if not den:
            assert c * b[0] != d * a[0] or c * b[1] != d * a[1]
            continue
        s = F(c * b[1] - d * a[1], den)
        t = F(d * a[0] - c * b[0], den)
        if 0 <= s <= 1 and 0 <= t <= 1:
            u, base = point(i, s), point(f, t)
            if u == base:
                assert u in (V[2], V[5])
                continue
            p, q = corners(u, base)
            if on_edge(p, j) and on_edge(q, k):
                result[i, f, j, k] = s, t, base[1] - u[1]
    return result


def test_paired_parity():
    # Positive distance inside. The negative derivative of the first
    # coordinate gives a single positive crossing at the second row.
    assert initial_contacts(1) == {
        (2, 6): (F(1, 31), F(2, 31), 0, 93),
        (4, 7): (F(13, 60), F(3, 20), 1, -360),
    }
    # The reversed probe misses the positive real cut entirely.
    assert initial_contacts(-1) == {}


def test_motion_separation_and_endpoint_clearance():
    # The lower path lies on 7x+5y=0. The other path first remains
    # at x <= 10, then at y >= 27. Both are separated from J by > 8.
    arc = V[2:6]
    assert all(7 * x + 5 * y == 0 for x, y in EDGES[0])
    assert min(7 * x + 5 * y for x, y in arc) == 75
    assert 75**2 > 8**2 * (7**2 + 5**2)
    assert min(x for x, _ in arc) - max(x for i in (8, 7) for x, _ in EDGES[i]) == 11
    assert min(y for _, y in EDGES[6]) - max(y for _, y in arc) == 21
    # For endpoint U and level > 0, Q.x > 30. At level zero the
    # endpoint cases are exactly the following two exterior points.
    hits = {}
    for i, f in product((2, 5), LOWER + UPPER):
        if D[f][1] == 0:
            assert V[f][1] != V[i][1]
            continue
        t = F(V[i][1] - V[f][1], D[f][1])
        if 0 <= t <= 1:
            q = corners(V[i], point(f, t))[1]
            assert q[0] == 30 and winding(q) == 0
            hits[i, f] = q[1]
    assert hits == {(2, 0): F(-114, 7), (5, 7): F(244, 9)}


def test_no_square_meets_the_recessed_arc():
    # In counterclockwise square order, a mixed square must have a
    # transition from K to J. Include the shared endpoints in both arcs.
    assert len(J) * len(K) * len(V)**2 == 1458
    assert all_squares() == {}
    # All-J impossible as well. J increases strictly in y and every
    # chord slope dx/dy is a weighted mean of these edge slopes.
    # Two perpendicular chords would have slope product -1.
    assert all(D[i][1] > 0 for i in J)
    slopes = [F(D[i][0], D[i][1]) for i in J]
    assert min(slopes) == -1 and max(slopes) == F(3, 5)
    assert min(slopes) * max(slopes) > -1


def test_two_horizontal_switches():
    # Each pair denotes U and B in the horizontal family. Interpolate
    # affinely on each leg. Between endpoint contacts both predictions
    # lie strictly inside. Check all edge intersections of each leg.
    lower = [
        (point(2, F(3, 4)), point(0, F(9, 20))),
        (point(2, F(79, 89)), point(0, F(174, 445))),
    ]
    upper = [
        (point(4, F(3, 5)), point(8, F(41, 110))),
        (point(4, F(3, 5)), V[8]),
        (point(4, F(1023, 1213)), point(7, F(1049, 1213))),
    ]
    for chain, expected in [
        (lower, {(0, 1, 4, 0), (0, 0, 7, 1)}),
        (upper, {(0, 0, 7, 0), (1, 1, 5, 1)}),
    ]:
        assert all(u[1] == b[1] and u[0] > b[0] for u, b in chain)
        hits = set()
        for leg, (first, last) in enumerate(zip(chain, chain[1:])):
            for k, (a, b) in enumerate(zip(corners(*first), corners(*last))):
                step = sub(b, a)
                assert winding(add(a, scale(F(1, 2), step))) == 1
                for j in range(len(V)):
                    den = det(step, D[j])
                    rhs = det(sub(V[j], a), D[j])
                    if not den:
                        assert rhs
                        continue
                    t = F(rhs, den)
                    if 0 <= t <= 1 and on_edge(add(a, scale(t, step)), j):
                        hits.add((leg, k, j, t))
        assert hits == expected


def test_square_on_complement():
    u = point(5, F(32431, 33809))
    b = point(5, F(2857, 33809))
    p, q = corners(u, b)
    assert p == point(7, F(25947, 33809))
    assert q == point(6, F(30740, 33809))
    assert len({u, b, p, q}) == 4


def test_both_exits_horizontal():
    # Q.x >= U.x + d on both active deformations. Hence d <= 30 - U.x.
    # The inequalities on entire edges follow by affinity.
    arc = V[2:6]
    assert min(x + y for x, y in arc) - max(x + y for x, y in EDGES[0]) == 3
    assert min(2*x for x, _ in arc) - max(x for i in (7, 8) for x, _ in EDGES[i]) - 30 == 2
    assert min(x for x, _ in arc) + min(y for _, y in EDGES[6]) - max(y for _, y in arc) > 30
