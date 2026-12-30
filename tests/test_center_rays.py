"""Regression examples for the four-ray argument. All coordinates are exact."""

from itertools import combinations, product


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def meets(a, b, c, d):
    for j in (0, 1):
        if (max(a[j], b[j]) < min(c[j], d[j])
                or max(c[j], d[j]) < min(a[j], b[j])):
            return False
    return turn(a, b, c) * turn(a, b, d) <= 0 and turn(c, d, a) * turn(c, d, b) <= 0


def winding(edges, p):
    assert not any(meets(a, b, p, p) for a, b in edges)
    return sum((a[1] <= p[1] < b[1] and turn(a, b, p) > 0)
               - (b[1] <= p[1] < a[1] and turn(a, b, p) < 0) for a, b in edges)


def test_additional_mark_does_not_determine_exterior():
    """O and Q lie inside. The C to A arc still has odd intersection with OQ."""
    o, a, b, c, d, q = (0, 0), (4, 0), (8, 8), (0, 12), (-2, 2), (-4, 4)
    polygon = [a, (16, 0), (16, 20), (-12, 20), (-12, 0), (-3, 0), (-3, 6),
               (-8, 6), (-8, 16), (12, 16), (12, 4), b, c, d, (0, -4)]
    edges = list(zip(polygon, polygon[1:] + polygon[:1]))
    assert len(set(polygon)) == len(polygon)
    for e, f in combinations(edges, 2):
        if set(e).isdisjoint(f):
            assert not meets(*e, *f)
    assert all(turn(polygon[j - 2], polygon[j - 1], polygon[j]) for j in range(len(polygon)))
    assert winding(edges, o) == winding(edges, q) == 1

    # The open spokes miss every edge, including any collinear extension.
    for v in (a, b, c, d):
        for e in edges:
            if v not in e:
                assert not meets(o, v, *e)
            elif not turn(o, *e):
                w = next(x for x in e if x != v)
                assert not meets(o, v, w, w)
    assert (b[0] - a[0], b[1] - a[1]) == (c[1] - b[1], b[0] - c[0])
    assert tuple(x + y - z for x, y, z in zip(a, c, b)) == q
    assert tuple(2 * x for x in d) == q
    assert [j for j, e in enumerate(edges) if meets(o, q, *e)] == [5, 12, 13]
    assert turn(o, q, c) * turn(o, q, polygon[14]) < 0


def test_cost_and_canonical_order():
    """Start with a tangent square, deflate, and check the order of its seam slots."""
    for a, e in product(range(2, 15), repeat=2):
        c = a + 2 * e
        levels = [a*a, (a+c)**2 // 2, c*c, (c-a)**2 // 2]
        for z in (1, min(levels)-1):
            r, m, p, n = (v-z for v in levels)
            assert r+p == m+n
            assert p > r > 0 and m > n > 0
            assert (m-n)**2 > 4*r*p and (p-r)**2 > 4*m*n
            assert (r+p+2*z)**2 == (r-p)**2 + (m-n)**2
    # Units of 45 degrees. The endpoints are identified in this order.
    pieces = []
    for j in (0, 3, 2, 1):
        start = (-j) % 8
        pieces.append((start, start + (5 if j == 0 else 1)))
    assert pieces == [(0, 5), (5, 6), (6, 7), (7, 8)]
