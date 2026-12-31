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
