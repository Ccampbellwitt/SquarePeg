"""A full support sweep with nonzero jump but no completing square in the product."""

from fractions import Fraction as F
from itertools import combinations, product


V = ((0, 0), (2, -16), (14, -13), (3, -8), (14, -1), (10, 14))
EDGES = tuple(zip(V, V[1:] + V[:1]))
J = (2, 3)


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


def test_recessed_arc_and_moving_base():
    def apart(i, j):
        return all(det(D[i], sub(z, V[i])) > 0 for z in EDGES[j]) or all(
            det(D[i], sub(z, V[i])) < 0 for z in EDGES[j]
        )

    assert sum(det(a, b) for a, b in EDGES) > 0
    for i, j in combinations(range(6), 2):
        if j == i + 1 or (i, j) == (0, 5):
            assert det(D[i], D[j])
        else:
            assert apart(i, j) or apart(j, i)
    assert [i for i, (x, _) in enumerate(V) if x <= 0] == [0]
    assert [i for i, (x, _) in enumerate(V) if x >= 14] == [2, 4]
    assert V[0] == (0, 0) and V[2][0] == V[4][0] == 14
    assert V[1][1] == -16 < min(y for _, y in V if y != -16)
    # Linear inequalities on closed edges. Uniform separation by 1.
    assert min(x for x, _ in V[2:5]) - max(x for x, _ in EDGES[0]) == 1
    assert max(V[1][1] - y for _, y in V[2:5]) == -3
    # At each endpoint Q.x = 14 + delta. When delta=0, Q is still
    # exterior since its height misses both contacts on the support.
    for i, height in ((2, F(-5, 8)), (4, F(103, 8))):
        u = V[i]
        t = F(u[1], V[1][1])
        b = point(0, t)
        assert 0 < t < 1 and b[1] == u[1]
        q = corners(u, b)[1]
        assert q == (14, height) and winding(q) == 0


def test_initial_jump():
    # U runs from V2 to V4. P=iU on the boundary is necessary for
    # a crossing of the positive imaginary ray. Count every intersection.
    hits = {}
    for i, j in product(J, range(6)):
        step = turn(D[i])
        rhs = sub(V[j], turn(V[i]))
        d = det(step, D[j])
        if not d:
            assert det(rhs, D[j]) != 0
            continue
        s = F(det(rhs, D[j]), d)
        t = F(det(rhs, step), d)
        if 0 <= s <= 1 and 0 <= t <= 1:
            assert 0 < s < 1 and 0 < t < 1
            p, q = corners(point(i, s), V[0])
            assert p == point(j, t)
            hits[i, j] = s, t, winding(q), det(D[j], step)
    # Positive signed distance inside. At the unique contributing row,
    # the first coordinate crosses from positive to negative.
    assert hits == {
        (2, 4): (F(45, 119), F(86, 119), 0, 119),
        (3, 5): (F(41, 104), F(99, 208), 1, -208),
    }


def test_no_square_on_full_swept_product():
    # U=V_i+s D_i and B=t D_0. For each pair of target edges the two
    # incidence equations are affine in (s,t). Test the closed intervals
    # without any restriction on the sign of B.y-U.y.
    for i, j, k in product(J, range(6), range(6)):
        p0, q0 = corners(V[i], V[0])
        ps, qs = corners(D[i], (0, 0))
        pt, qt = corners((0, 0), D[0])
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
            p, q = corners(point(i, s), point(0, t))
            assert not (on_edge(p, j) and on_edge(q, k))


def test_exact_horizontal_switch():
    # Horizontal bases have B=(-y/8,y) for each U=(x,y) on J. The two
    # predicted corners traverse line segments on each of the two edges.
    def predictions(u):
        return corners(u, point(0, F(-u[1], 16)))

    hits = {}
    for i, k, j in product(J, range(2), range(6)):
        start = predictions(V[i])[k]
        step = sub(predictions(V[i + 1])[k], start)
        den = det(D[j], step)
        rhs = det(D[j], sub(V[j], start))
        if not den:
            assert rhs
            continue
        s = F(rhs, den)
        if 0 <= s <= 1:
            pair = predictions(point(i, s))
            if on_edge(pair[k], j):
                hits[i, k, j] = s, winding(pair[1 - k])
    assert hits == {
        (2, 1, 4): (F(3, 373), 1),
        (3, 0, 5): (F(74, 201), 1),
        (3, 1, 4): (F(10, 13), 0),
    }
    # Between the first and second events neither corner can exit.
    assert all(winding(z) == 1 for z in predictions(V[3]))


def test_square_on_other_side_of_initial_base():
    # An actual square occurs going backward along the complementary arc.
    u = point(3, F(7999, 18608))
    b = point(5, F(9071, 9304))
    p, q = corners(u, b)
    assert b[1] > 0 > u[1]
    assert p == point(5, F(16405, 37216))
    assert q == point(4, F(2163, 9304))


def test_upper_motion_is_separated_with_no_rightward_chord():
    # B goes from V0 to V5. Its endpoint is highest, and its whole
    # path stays a vertical distance at least one above U.
    assert max(y for _, y in V) == V[5][1]
    assert min(y for _, y in EDGES[5]) - max(y for _, y in V[2:5]) == 1
    assert min(x for x, _ in V[2:5]) > V[0][0]
    # The two J edges increase strictly in height. No edge other
    # than J and the left edge enters the open height interval.
    assert V[2][1] < V[3][1] < V[4][1]
    for j in (1, 4, 5):
        assert (max(y for _, y in EDGES[j]) <= V[2][1] or
                min(y for _, y in EDGES[j]) >= V[4][1])
    assert max(x for x, _ in EDGES[0]) < min(x for x, _ in V[2:5])
    assert max(x for x, _ in V) == V[2][0] == V[4][0]
