"""Exact support-pocket example in the C4 kite calculation, section 9.

Edges are closed. We keep a set of radial hits so shared vertices
are counted once, then check the local crossing on both incident edges.
"""

from fractions import Fraction as F
from itertools import combinations

VERTICES = (
    (0, 0), (25, -60), (10, -14), (5, -10), (10, -6), (25, -2),
    (20, 0), (10, 6), (5, 10), (10, 14), (1, 8),
)
EDGES = tuple(zip(VERTICES, VERTICES[1:] + VERTICES[:1]))


def add(u, v):
    return u[0] + v[0], u[1] + v[1]


def sub(u, v):
    return u[0] - v[0], u[1] - v[1]


def scale(k, u):
    return k * u[0], k * u[1]


def quarter(u):
    return -u[1], u[0]


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def on_edge(z, edge):
    a, b = edge
    return cross(sub(b, a), sub(z, a)) == 0 and all(
        min(x, y) <= value <= max(x, y) for value, x, y in zip(z, a, b)
    )


def strictly_one_side(edge, other):
    a, b = edge
    c, d = other
    u = sub(b, a)
    return cross(u, sub(c, a)) * cross(u, sub(d, a)) > 0


def test_simple_polygon_and_support_gap():
    v = VERTICES
    assert sum(cross(a, b) for a, b in EDGES) > 0
    assert len(set(v)) == len(v)
    for first, second in combinations(EDGES, 2):
        a, b = first
        c, d = second
        if b == c or d == a:
            assert cross(sub(b, a), sub(d, c))
        else:
            assert strictly_one_side(first, second) or strictly_one_side(second, first)
    assert [i for i, (x, _) in enumerate(v) if x <= 0] == [0]
    assert [i for i, (x, _) in enumerate(v) if x >= 25] == [1, 5]
    # The symmetric family is affine between these three pairs of vertices.
    for i, a in enumerate((6, 10, 14)):
        h = 5 + F(5, 4) * abs(a - 10)
        assert (h, -a) == v[4 - i]
        assert (h, a) == v[7 + i]
    assert v[6] == (20, 0)


def test_all_right_triangles_at_supported_vertex():
    # Q = 0. Every square through Q would have some C, iC and C+iC on edges.
    triangles = {}
    radial = set()
    for i, (a, b) in enumerate(EDGES):
        u = sub(b, a)
        for j, (c, d) in enumerate(EDGES):
            v = sub(d, c)
            det = cross(quarter(u), v)
            delta = sub(c, quarter(a))
            if det == 0:
                # There is no untested collinear overlap.
                assert cross(delta, v) != 0
                continue
            s, t = F(cross(delta, v), det), F(cross(delta, quarter(u)), det)
            if not (0 <= s <= 1 and 0 <= t <= 1):
                continue
            z = add(a, scale(s, u))
            assert quarter(z) == add(c, scale(t, v))
            if z == (0, 0):
                continue
            assert 0 < s < 1 and 0 < t < 1
            triangles[i, j] = z
            target = add(z, quarter(z))
            assert not any(on_edge(target, edge) for edge in EDGES)
            # Positive order Q, C, M, B. No wrap across Q is permitted.
            if i >= j:
                continue
            for k in range(i, j + 1):
                p, q = EDGES[k]
                w = sub(q, p)
                den = cross(target, w)
                if den == 0:
                    assert cross(p, w) != 0
                    continue
                r, u0 = F(cross(p, w), den), F(cross(p, target), den)
                if r > 1 and 0 <= u0 <= 1 and i + s < k + u0 < j + t:
                    radial.add((i, j, k + u0, r))
    assert triangles == {
        (0, 6): (F(300, 61), F(-720, 61)),
        (2, 6): (F(210, 37), F(-390, 37)),
        (3, 7): (F(70, 9), F(-70, 9)),
        (4, 8): (F(970, 91), F(-530, 91)),
        (4, 9): (F(590, 53), F(-302, 53)),
    }
    assert radial == {(3, 7, 6, F(9, 7))}
    assert VERTICES[5][1] < VERTICES[6][1] == 0 < VERTICES[7][1]


def test_exact_square_elsewhere():
    a, b = EDGES[3]
    p = add(a, scale(F(545, 8733), sub(b, a)))
    h = (F(89870, 8733), F(45800, 8733))
    q, s = add(p, h), add(p, quarter(h))
    square = (p, q, add(q, quarter(h)), s)
    assert len(set(square)) == 4 and (0, 0) not in square
    for z, i in zip(square, (3, 4, 6, 10)):
        assert on_edge(z, EDGES[i])
