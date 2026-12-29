"""A full-angle obstruction for fixed tilts and an escape by changing arcs.

Only the polygonal computations are performed here. The angle argument,
jump transfer and perturbation theorem are in docs/slanted-selection.md.
"""

from fractions import Fraction as F
from itertools import combinations, product


V = ((0,0),(250,-350),(179,-4922),(259,-349),(300,-270),(240,-120),
     (210,-90),(300,60),(280,300),(50,270),(100,0))
EDGES = tuple(zip(V, V[1:] + V[:1]))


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
    hull = (0,2,4,7,8,9)
    for i,j in zip(hull,hull[1:]+hull[:1]):
        assert all(det(sub(V[j],V[i]),sub(z,V[i]))>0
                   for k,z in enumerate(V) if k not in (i,j))


def initial_contacts(sign, J, b):
    # Test iU for the original probe (positive imaginary ray), and -iU
    # for the reversed probe (positive real ray). In either case U plus
    # this rotated vector must be strictly inside at a contributing hit.
    hits = {}
    for i, j in product(J, range(len(V))):
        step = scale(sign, turn(D[i]))
        rhs = sub(sub(V[j], b), scale(sign, turn(sub(V[i], b))))
        den = det(step, D[j])
        if not den:
            assert det(rhs, D[j]) != 0
            continue
        s = F(det(rhs, D[j]), den)
        t = F(det(rhs, step), den)
        if 0 <= s <= 1 and 0 <= t <= 1:
            assert 0 < s < 1 and 0 < t < 1
            u = point(i, s)
            r = add(b, scale(sign, turn(sub(u, b))))
            assert r == point(j, t)
            hits[i, j] = s, t, winding(add(u, sub(r,b))), det(D[j], step)
    return hits


def all_squares(J):
    K = tuple(i for i in range(len(V)) if i not in J)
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
                assert u in (V[J[0]], V[(J[-1]+1)%len(V)])
                continue
            p, q = corners(u, base)
            if on_edge(p, j) and on_edge(q, k):
                result[i, f, j, k] = s, t, base[1] - u[1]
    return result


def test_gaps():
    # A square meeting two closed arcs has a transition into the chosen arc.
    # Two noncollinear segments meeting only at their common endpoint
    # cannot contain a square. Two opposite sides would need parallel
    # segments and two diagonals would cross in their interiors. The third gap is a graph
    # with all chord slopes dx/dy between -1 and 3/5.
    for J in ((0,1),(2,3),(4,5,6)):
        assert all_squares(J) == {}
    J = (4,5,6)
    assert all(D[i][1] > 0 for i in J)
    slopes = [F(D[i][0],D[i][1]) for i in J]
    assert min(slopes)*max(slopes)>-1
    assert initial_contacts(1,J,V[0]) == {
        (4,8):(F(1,31),F(2,31),0,9300),
        (6,9):(F(13,60),F(3,20),1,-36000)}
    assert initial_contacts(-1,J,V[0]) == {}


def test_fourth():
    # n0,n2 bound the cone at vertex 2, and w opposes the fourth gap.
    n0,n2,w = ( -4922,-179 ),(4652,-121),(270,-50)
    assert n0 == scale(-1,turn(sub(V[2],V[0])))
    assert n2 == scale(-1,turn(sub(V[4],V[2])))
    assert w == turn(sub(V[0],V[9]))
    dot = lambda a,b: a[0]*b[0]+a[1]*b[1]
    assert det(n0,w)>0 and det(w,n2)>0 and det(n0,n2)>0
    # Deficit delta of cone from pi has tangent below 1/10. Both
    # distances from w to the bounding rays exceed arctan(1/10).
    assert 0 < 10 * det(n0,n2) < -dot(n0,n2)
    assert 10*det(n0,w)>dot(n0,w)
    assert 10*det(w,n2)>dot(w,n2)
    for sign in (1,-1):
        assert initial_contacts(sign,(9,10),V[2]) == {}
    assert all_squares((9,10))

def test_admissible_range():
    # Every normal cone of the hull has angle less than the angle of
    # (-100,1). All slopes k <= -100 keep V0 as the unique other support.
    hull = (0, 2, 4, 7, 8, 9)
    normals = [scale(-1, turn(sub(V[j], V[i])))
               for i, j in zip(hull, hull[1:]+hull[:1])]
    for v, w in zip(normals, normals[1:]+normals[:1]):
        dot = v[0]*w[0]+v[1]*w[1]
        assert det(v, w) > 0 and 100*det(v, w) > -dot
    assert V[0] == (0, 0)
    assert all(x > 0 and -100*x+y < 0 for x, y in V[1:])


def test_two_stage_transfer():
    # First motion takes U over edges 4,5,6 and B backwards over 10,9.
    # Second motion continues U along edge 7, using the same B arc.
    # Q clears a support line on each outside wall, by affinity.
    anchors = V[9], V[10], V[0]
    assert min(corners(V[4], b)[1][0] for b in anchors) == 570
    assert min(corners(u, V[9])[1][0] for u in V[4:8]) == 510
    assert min(corners(u, b)[1][1] for u in V[7:9] for b in (V[0], V[9])) == 310
    assert min(corners(V[8], b)[1][1] for b in anchors) == 480
    assert min(u[0]-b[0] for u in V[7:9] for b in anchors) == 180
    assert min(u[0]-b[0] for u in V[4:8] for b in anchors) == 110
    assert max(x for x, _ in V) == max(y for _, y in V) == 300
    # Opposite orientation at V7 gives a single contributing crossing.
    assert initial_contacts(-1, (9, 10), V[7]) == {
        (9, 7): (F(277, 329), F(285, 329), 1, 65800),
        (10, 8): (F(8, 23), F(4, 23), 0, -23000),
    }
    b = point(9, F(25947, 33809))
    u = point(7, F(2857, 33809))
    assert corners(u, b) == (point(8, F(30740, 33809)), point(7, F(32431, 33809)))


def near_edge(i, interval, p, q, radius):
    """Outer interval for p+t(q-p) to come within radius of edge i in sup norm."""
    a, b = EDGES[i]
    d = D[i]
    step = sub(q, p)
    bounds = [(min(a[j], b[j])-radius, max(a[j], b[j])+radius,
               p[j], step[j]) for j in (0, 1)]
    limit = sum(map(abs, d))*radius
    bounds.append((-limit, limit, det(d, sub(p, a)), det(d, step)))
    for low, high, init, velocity in bounds:
        if not velocity:
            if low <= init <= high:
                continue
            return 1, 0
        r, s = sorted((F(low-init, velocity), F(high-init, velocity)))
        interval = max(interval[0], r), min(interval[1], s)
    return interval


def test_clearance():
    # On either initial row one of the two predictions is always farther
    # than the specified radius from every edge of the reference curve.
    for arc, anchor, move_u, radius in [((4, 5, 6), V[0], True, 2),
                                        ((9, 10), V[7], False, 8)]:
        for i, j, k in product(arc, range(len(V)), range(len(V))):
            (p, q), (r, s) = [corners(v, anchor) if move_u else corners(anchor, v)
                              for v in EDGES[i]]
            window = near_edge(j, (0, 1), p, r, radius)
            lo, hi = near_edge(k, window, q, s, radius)
            assert lo > hi
