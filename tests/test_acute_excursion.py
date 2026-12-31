"""A fixed acute pin can give both colors with no square at that pin.

Exact segment tests for the polygon and center path in acute-excursion.md.
The polygon is traversed clockwise. Only parities are used.
"""

from fractions import Fraction as F
from itertools import combinations


POLYGON = [(0, 0), (0, 38), (-55, 100), (260, 100), (279, -150),
           (196, -755), (-705, -755), (-695, -520), (-1540, -511),
           (-1513, 544), (-491, 535), (-457, -513), (-555, -510),
           (-545, -681), (88, -681), (-2, -215)]
PATH = [(-1000, 0), (-625, -400), (-625, -718), (141, -718), (100, 0)]
PINS = [(0, 0), (100, 100)]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def advance(a, b, t):
    return a[0] + t*b[0], a[1] + t*b[1]


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]


def turn(a):
    return -a[1], a[0]


def half(a):
    return (a[0]-a[1])*F(1, 2), (a[0]+a[1])*F(1, 2)


def edges(polygon):
    return list(zip(polygon, polygon[1:] + polygon[:1]))


def on(p, a, b):
    return det(sub(a, p), sub(b, p)) == 0 and dot(sub(a, p), sub(b, p)) <= 0


def intersect(a, b, c, d):
    u, v, w = sub(b, a), sub(d, c), sub(c, a)
    den = det(u, v)
    if den == 0:
        return {p for p in (a, b, c, d) if on(p, a, b) and on(p, c, d)}
    x, y = F(det(w, v), den), F(det(w, u), den)
    return {advance(a, u, x)} if 0 <= x <= 1 and 0 <= y <= 1 else set()


def winding(point, polygon):
    count = 0
    for a, b in edges(polygon):
        assert not on(point, a, b)
        y = point[1]
        cross = det(sub(b, a), sub(point, a))
        count += (a[1] <= y < b[1] and cross > 0) - (b[1] <= y < a[1] and cross < 0)
    return count


def nearest(o):
    def foot(a, b):
        u = sub(b, a)
        return advance(a, u, max(0, min(1, F(dot(sub(o, a), u), dot(u, u)))))

    feet = {foot(a, b) for a, b in edges(POLYGON)}
    dist = {p: dot(sub(p, o), sub(p, o)) for p in feet}
    least = min(dist.values())
    return least, {p for p in feet if dist[p] == least}


def test_disks_and_path():
    assert len(set(POLYGON)) == len(POLYGON)
    for e, f in combinations(edges(POLYGON), 2):
        assert intersect(*e, *f) == set(e).intersection(f)
    for a, b in zip(PATH, PATH[1:]):
        for c, d in edges(POLYGON):
            assert not intersect(a, b, c, d)
    assert winding(PATH[0], POLYGON) == -1
    assert nearest(PATH[0])[0] > 500**2
    assert nearest(PATH[-1]) == (100**2, set(PINS))
    arc = [PINS[0], *POLYGON[1:3], PINS[1]]
    for p in arc:
        for o, bound in [(PATH[0], 1200), (PATH[-1], 185)]:
            assert dot(sub(p, o), sub(p, o)) < bound**2


def counts(pin):
    polygon = [sub(v, pin) for v in POLYGON]
    path = [sub(v, pin) for v in PATH]
    diagonal = list(map(half, polygon))
    adjacent = list(map(turn, polygon))
    loop = list(map(half, path)) + path[::-1]
    inside = outside = 0
    for a, b in edges(polygon):
        for c, d in edges(diagonal):
            for p in intersect(a, b, c, d):
                if p == (0, 0):
                    continue
                assert p not in (a, b, c, d)
                assert det(sub(b, a), sub(d, c)) != 0
                # Every noncollapsed hit must be clear of the third boundary.
                color = winding(p, adjacent)
                if winding(p, loop) % 2:
                    if color:
                        inside += 1
                    else:
                        outside += 1
    return inside, outside


def test_pin_colors_and_absence_of_a_square_at_either_pin():
    assert counts(PINS[0]) == (4, 2)
    assert counts(PINS[1]) == (3, 1)


def moving_contact(s, ea, ed):
    """Return the actual A, its fourth-corner winding, and sweep winding."""
    pin = (0, s)
    local = [sub(v, pin) for v in POLYGON]
    path = [sub(v, pin) for v in PATH]
    a, b = edges(local)[ea]
    c, d = edges(list(map(half, local)))[ed]
    hits = intersect(a, b, c, d)
    assert len(hits) == 1 and hits.isdisjoint((a, b, c, d))
    p, = hits
    color = winding(p, list(map(turn, local)))
    weight = winding(p, list(map(half, path)) + path[::-1])
    return advance(pin, p, 1), color, weight


def test_individual_acute_hits_can_cross_a_fixed_cut():
    # Exact endpoints of two affine moves, on the same center path.
    for s in [F(0), F(1, 4), F(1, 2), F(3, 4), F(1)]:
        for ea, ed, a0, a1, color, weight in [
            (4, 14, (F(49544407, 183794), F(-40209365, 183794)),
             (F(24781873, 91897), F(-20034200, 91897)), 0, 1),
            (13, 6, (-20, -681), (F(-933, 49), -681), -1, -1),
        ]:
            assert a0 != a1
            actual = moving_contact(s, ea, ed)
            assert actual == (advance(a0, sub(a1, a0), s), color, weight)

# A nonconstant bisector of common disks may expose a fixed pair of
# physical points on a Jordan polygon. Here the pole is the origin.
TANGENT = [(0, 0), (10, 0), (10, -4), (200, -4), (200, -5),
           (10, -5), (10, -10), (5, -6), (-7, -6), (-8, -18),
           (0, -20), (-10, -25), (-14, 2)]
ACCESS = [(190, F(-9, 2)), (3, F(-9, 2)), (0, 0)]


def test_moving_centers_and_fixed_tangencies():
    boundary = edges(TANGENT)
    second = list(map(half, TANGENT))
    third = list(map(turn, TANGENT))
    for e, f in combinations(boundary, 2):
        assert intersect(*e, *f) == set(e).intersection(f)
    for a, b in boundary:
        for u, v in zip(ACCESS, ACCESS[1:]):
            assert intersect(a, b, u, v) <= {(0, 0)}
        for c, d in edges(second):
            both = intersect(a, b, c, d)
            assert len(both) <= 1  # no overlapping subsegments
            for p in both - {(0, 0)}:
                assert all(not on(p, *g) for g in edges(third))
    assert winding(ACCESS[0], TANGENT) == -1
    assert winding((10, 0), third) == 0
    loop = list(map(half, ACCESS)) + ACCESS[::-1]
    # For each X the difference |X-A|² - |P-A|² is affine in y.
    # The two endpoint checks therefore cover the entire closed interval.
    for y in [F(2), F(11, 5)]:
        a = (15, y)
        for polygon, p in [(TANGENT, (10, 0)), (second, (10, 0)), (third, (20, 0))]:
            for u, v in edges(polygon):
                w = sub(v, u)
                t = max(0, min(1, F(dot(sub(a, u), w), dot(w, w))))
                x = advance(u, w, t)
                gap = dot(sub(x, a), sub(x, a)) - (25 + y*y)
                assert gap >= 0 and (gap > 0 or x == p)
            assert p in polygon
            assert winding(a, polygon) == 0
        assert winding(a, loop) == 1
    for e in edges(loop):
        assert not intersect((15, 2), (15, F(11, 5)), *e)

def test_only_one_selected_radial_correction_at_the_second_pin():
    """The true triangle need not have a shorter correction on its missing ray."""
    origin = (0, 0)
    polygon = [sub(v, PINS[1]) for v in POLYGON]
    path = [sub(v, PINS[1]) for v in PATH]
    copies = [polygon, list(map(half, polygon)), list(map(turn, polygon))]
    loop = list(map(half, path)) + path[::-1]

    def active(p, j):
        return any(on(p, u, v) for u, v in edges(copies[j]))

    def selected(p):
        if p == origin:
            return False
        for j, poly in enumerate(copies):
            if not active(p, j) and bool(winding(p, poly)) != (j == 2):
                return False
        return winding(p, loop) % 2 == 1

    doubles = [set() for _ in copies]
    for j in range(3):
        for a, b in edges(copies[(j + 1) % 3]):
            for c, d in edges(copies[(j + 2) % 3]):
                hits = intersect(a, b, c, d)
                assert len(hits) <= 1  # an entire overlap would need a different test
                for p in hits:
                    if selected(p):
                        assert not active(p, j)
                        doubles[j].add(p)
    assert list(map(len, doubles)) == [1, 1, 3]
    pairs = set()
    bound = max(dot(v, v) for poly in copies for v in poly)
    for j, points in enumerate(doubles):
        for p in points:
            end = advance(origin, p, 10**8)
            assert dot(end, end) > bound
            for a, b in edges(copies[j]):
                hits = intersect(origin, end, a, b)
                assert len(hits) <= 1
                for q in hits:
                    if selected(q):
                        pairs.add((j, p, q))
    (j, p, q), = pairs
    assert j == 1  # D is the missing slot
    assert q == advance(origin, p, F(82163543, 74406891))
    for poly in copies:
        for a, b in edges(poly):
            assert intersect(p, q, a, b) <= {p, q}
    for a, b in edges(loop):
        assert not intersect(p, q, a, b)
    assert selected(advance(p, sub(q, p), F(1, 2)))
