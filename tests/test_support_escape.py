"""Exact moving-base and midpoint checks on the support-pocket polygon.

The signed probe f is positive inside. For the base B and U on the
recessed arc, the two remaining corners are P = B + i(U-B) and
Q = U + i(U-B). We follow f(P) + i f(Q) with U in polygon order.
"""

import runpy
from fractions import Fraction as F
from pathlib import Path

kite = runpy.run_path(str(Path(__file__).with_name("test_support_kite.py")))
V, EDGES = kite["VERTICES"], kite["EDGES"]
add, sub, scale = kite["add"], kite["sub"], kite["scale"]
quarter, cross, on_edge = kite["quarter"], kite["cross"], kite["on_edge"]
J = range(1, 5)
BASE_PATH = (V[0], V[10], V[9])


def direction(i):
    start, end = EDGES[i]
    return sub(end, start)


def along(i, s):
    return add(V[i], scale(s, direction(i)))


def completion(u, base):
    step = quarter(sub(u, base))
    return add(base, step), add(u, step)


def winding(z):
    """Count upward ray crossings, with the left x endpoint included."""
    total = 0
    for a, b in EDGES:
        assert not on_edge(z, (a, b))
        if min(a[0], b[0]) <= z[0] < max(a[0], b[0]):
            dx, dy = sub(b, a)
            if a[1] + F(z[0] - a[0], dx) * dy > z[1]:
                total += 1 if dx < 0 else -1
    return total


def test_initial_positive_imaginary_ray():
    # At B=0 the first coordinate vanishes exactly when iU meets an edge.
    # Solve every closed edge pair. The second coordinate is positive
    # precisely when Q is strictly inside the positively oriented polygon.
    assert V[0] == (0, 0)
    assert sum(cross(a, b) for a, b in EDGES) > 0
    roots, crossings = {}, {}
    for i in J:
        step = quarter(direction(i))
        for j, (a, _) in enumerate(EDGES):
            edge = direction(j)
            delta = sub(a, quarter(V[i]))
            det = cross(step, edge)
            if not det:
                assert cross(delta, edge) != 0  # No collinear overlaps.
                continue
            s = F(cross(delta, edge), det)
            t = F(cross(delta, step), det)
            if not (0 <= s <= 1 and 0 <= t <= 1):
                continue
            assert 0 < s < 1 and 0 < t < 1
            u = along(i, s)
            p, q = completion(u, V[0])
            assert p == along(j, t)
            index = winding(q)
            assert index in (0, 1)
            roots[i, j] = (s, t, index)
            if index:
                # Inside is left of the oriented edge. A negative first
                # derivative crosses the upper ray counterclockwise.
                derivative = cross(edge, step)
                assert derivative != 0
                crossings[i, j] = (u, p, q, derivative)
    assert roots == {
        (2, 6): (F(32, 37), F(35, 37), 0),
        (3, 7): (F(5, 9), F(4, 9), 1),
        (4, 8): (F(4, 91), F(15, 91), 0),
        (4, 9): (F(4, 53), F(76, 159), 0),
    }
    a = F(70, 9)
    assert crossings == {(3, 7): ((a, -a), (a, a), (2 * a, 0), -9)}


def test_moving_base_escape_and_separation():
    assert BASE_PATH == ((0, 0), (1, 8), (10, 14))
    assert tuple(reversed(EDGES[10])) == BASE_PATH[:2]
    assert tuple(reversed(EDGES[9])) == BASE_PATH[1:]
    assert max(x for x, _ in V) == 25
    arc = V[1:6]
    # These inequalities are affine on every edge or product of edges.
    # In particular |U-B| >= 2 even when the base is no longer extreme.
    assert max(y for _, y in arc) == -2
    assert min(y for _, y in BASE_PATH) == 0
    assert min(b[1] - u[1] for u in arc for b in BASE_PATH) == 2
    # At both ends of J, f(Q) stays negative throughout the path.
    for u, bound in ((arc[0], 85), (arc[-1], 27)):
        assert min(completion(u, b)[1][0] for b in BASE_PATH) == bound > 25
    # At the final base all Q lie strictly to the right of the polygon.
    assert min(completion(u, BASE_PATH[-1])[1][0] for u in arc) == 29 > 25


def test_square_on_first_leg_with_prescribed_rotation():
    # Orient the square from the existing rational certificate so B runs
    # from V0 toward V10 and U is on J. The vertex order is B,U,Q,P.
    u = along(3, F(545, 8733))
    h = (F(89870, 8733), F(45800, 8733))
    base = add(u, quarter(h))
    assert base == scale(F(590, 8733), V[10]) == along(10, F(8143, 8733))
    p, q = completion(u, base)
    assert q == add(u, h) == along(4, F(3262, 8733))
    assert p == add(base, h) == along(6, F(8420, 8733))
    assert len({base, u, q, p}) == 4
    assert cross(sub(u, base), sub(p, base)) > 0
    # Local defining functions use the two inward edge normals. Columns
    # are increasing U parameter and increasing base-path parameter.
    du, db = direction(3), V[10]
    dp = (quarter(du), sub(db, quarter(db)))
    dq = (add(du, quarter(du)), scale(-1, quarter(db)))
    rows = [
        tuple(cross(direction(i), v) for v in derivatives)
        for i, derivatives in ((6, dp), (4, dq))
    ]
    assert cross(*rows) == 17466


def test_equal_perpendicular_family_and_exact_midpoint_floor():
    # Translation by 20i sends both lower edges onto upper edges in order.
    # U=(h,-a), P=(h,20-a), B=0, Q=(20,0). All the affine identities
    # below extend from the three vertices across the two entire edges.
    base, q = V[0], V[6]
    assert sub(q, base) == (20, 0)
    offsets = []
    for i, a in enumerate((14, 10, 6), start=2):
        h = 5 + F(5, 4) * abs(a - 10)
        u, p = V[i], V[i + 5]
        assert u == (h, -a) and p == (h, 20 - a)
        assert sub(p, u) == quarter(sub(q, base)) == (0, 20)
        assert 5 <= h <= 10
        delta = scale(F(1, 2), sub(add(u, p), add(base, q)))
        assert delta == (h - 10, 10 - a)
        offsets.append(delta)
    assert offsets == [(0, -4), (-5, 0), (0, 4)]
    # Orthogonal projection gives the true minimum on each segment,
    # including all intermediate tuples.
    for start, end in zip(offsets, offsets[1:]):
        step = sub(end, start)
        length_sq = cross(step, quarter(step))
        s = F(-cross(start, quarter(step)), length_sq)
        assert 0 < s < 1
        assert F(cross(start, step) ** 2, length_sq) == F(400, 41)
    # The radial configuration has strictly positive relative offset.
    u = along(3, F(5, 9))
    p = add(u, (0, 20))
    assert on_edge(p, EDGES[8])
    delta = scale(F(1, 2), sub(add(u, p), add(base, q)))
    assert delta == scale(F(2, 7), sub(base, u))

def test_all_lower_arc_squares():
    # B on edge 0. Solve both corner line conditions simultaneously
    # in the B and U parameters, then check the finite edges exactly.
    slope = V[1]
    p_b = sub(slope, quarter(slope))
    q_b = scale(-1, quarter(slope))
    positive, collapsed = {}, 0
    for i in J:
        p0, q0 = completion(V[i], V[0])
        p_u = quarter(direction(i))
        q_u = add(direction(i), p_u)
        for j, (c, _) in enumerate(EDGES):
            a = cross(p_b, direction(j)), cross(p_u, direction(j))
            r = cross(sub(c, p0), direction(j))
            for k, (w, _) in enumerate(EDGES):
                b = cross(q_b, direction(k)), cross(q_u, direction(k))
                t = cross(sub(w, q0), direction(k))
                det = cross(a, b)
                assert det
                m = F(r * b[1] - a[1] * t, det)
                n = F(a[0] * t - r * b[0], det)
                if not (0 <= m <= 1 and 0 <= n <= 1):
                    continue
                base, u = along(0, m), along(i, n)
                p, q = completion(u, base)
                if not (on_edge(p, EDGES[j]) and on_edge(q, EDGES[k])):
                    continue
                if base == u:
                    assert base == V[1]
                    collapsed += 1
                    continue
                assert len({base, u, p, q}) == 4
                assert add(base, q) == add(u, p)
                assert sub(p, u) == quarter(sub(q, base))
                positive[i, j, k] = m, n, base[1] - u[1]
    assert collapsed == 4
    assert positive == {
        (1, 0, 2): (F(4706, 15365), F(2873, 3073), F(-4250, 3073)),
        (2, 0, 3): (F(17, 89), F(69, 89), F(-50, 89)),
        (3, 7, 6): (F(8, 1625), F(281, 325), F(406, 65)),
        (4, 10, 6): (F(1048, 7859), F(2006, 7859), F(-23750, 7859)),
    }
    base, u = along(0, F(8, 1625)), along(3, F(281, 325))
    p, q = completion(u, base)
    assert p == along(7, F(236, 325)) and q == along(6, F(144, 325))
    assert cross(sub(u, base), sub(p, base)) == F(104488, 845)


def test_horizontal_first_corner_cannot_have_second_inside():
    # Parameterize all horizontal bases on edge 0 times J by U.
    # At every noncollapsed P contact, Q is strictly outside.
    def horizontal(u):
        m = F(-u[1], 60)
        assert 0 <= m <= 1
        return completion(u, along(0, m))

    hits = set()
    for i in J:
        p0, _ = horizontal(V[i])
        step = sub(horizontal(V[i + 1])[0], p0)
        for j, (c, _) in enumerate(EDGES):
            edge = direction(j)
            det = cross(step, edge)
            vec = sub(c, p0)
            if not det:
                assert cross(vec, edge)
                continue
            m, n = F(cross(vec, edge), det), F(cross(vec, step), det)
            if not (0 <= m <= 1 and 0 <= n <= 1):
                continue
            u = along(i, m)
            p, q = horizontal(u)
            assert p == along(j, n)
            if u == V[1]:
                assert p == q == u
                continue
            assert winding(q) == 0
            hits.add(u[1])
    assert hits == {F(-3156, 209), F(-13), F(-453, 98)}
