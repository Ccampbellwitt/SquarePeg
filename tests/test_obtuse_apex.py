"""Exact certificates for the obtuse triangle example. Run with Python 3."""
from fractions import Fraction as F
from itertools import combinations


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def at(edge, t):
    a, b = edge
    return tuple(x+t*(y-x) for x, y in zip(a, b))


def edges(v):
    return tuple(zip(v, v[1:]+v[:1]))


def predictions(b, u):
    x, y = sub(u, b)
    return add(b, (-y, x)), add(u, (-y, x))


def touches(path, edge):
    """Closed parameter interval of hits, or None. Includes collinear overlaps."""
    a, b = path
    c, d = edge
    v, w, r = sub(b, a), sub(d, c), sub(c, a)
    den = det(v, w)
    if den:
        s, t = F(det(r, w), den), F(det(r, v), den)
        return (s, s) if 0 <= s <= 1 and 0 <= t <= 1 else None
    if det(r, w):
        return None
    i = 0 if v[0] else 1
    if not v[i]:
        j = 0 if w[0] else 1
        return (0, 1) if 0 <= F(-r[j], w[j]) <= 1 else None
    lo, hi = sorted((F(c[i]-a[i], v[i]), F(d[i]-a[i], v[i])))
    return (max(0, lo), min(1, hi)) if lo <= 1 and hi >= 0 else None


def hits(path, polygon):
    return [t for edge in polygon if (t := touches(path, edge)) is not None]


def sign(z, polygon):
    if hits((z, z), polygon):
        return 0
    winding = 0
    for a, b in polygon:
        side = det(sub(b, a), sub(z, a))
        if a[1] <= z[1] < b[1] and side > 0:
            winding += 1
        if b[1] <= z[1] < a[1] and side < 0:
            winding -= 1
    assert winding in (0, 1)
    return 2*winding-1


def verify(v):
    """Positive simple polygon in the triangle and no square with A as a vertex."""
    e = edges(v)
    assert sum(det(a, b) for a, b in e) > 0
    for x, y in v:
        assert -1 <= y <= 0 and abs(x) <= -2*y
    for i, j in combinations(range(len(v)), 2):
        expect = (1, 1) if j == i+1 else (0, 0) if i == 0 and j == len(v)-1 else None
        assert touches(e[i], e[j]) == expect
    # A square using A can always be ordered counterclockwise with B=A.
    # P and Q each move affinely as U traverses a single edge.
    for edge in e:
        p, q = zip(*(predictions(v[0], u) for u in edge))
        for a, b in hits(p, e):
            for c, d in hits(q, e):
                lo, hi = max(a, c), min(b, d)
                if lo <= hi:
                    assert lo == hi and at(edge, lo) == v[0]


def loop(v):
    """Compute the winding by exact positive-real-axis crossings in all six steps."""
    a, d, end = v[0], v[1], v[-1]
    polygon = edges(v)
    steps = ((a, v[1:], True), (end, (a, d), False),
             (d, (end, a), True), (a, v[1:], False),
             (end, (a, d), True), (d, (end, a), False))
    states = []
    for j, (fixed, arc, fixed_b) in enumerate(steps):
        for i, edge in enumerate(zip(arc, arc[1:])):
            pairs = [(fixed, x) if fixed_b else (x, fixed) for x in edge]
            p, q = zip(*(predictions(*pair) for pair in pairs))
            # Status is constant on each open cell. Treat isolated contacts
            # and any intervals on the boundary separately.
            cuts = {F(0), F(1)}
            for path in (p, q):
                for a0, a1 in hits(path, polygon):
                    cuts.update((a0, a1))
            cuts = sorted(cuts)
            for l, r in zip(cuts, cuts[1:]):
                for s in (l, (l+r)/2):
                    status = sign(at(p, s), polygon), sign(at(q, s), polygon)
                    assert status != (0, 0)
                    states.append((status, j, i, s))
    winding, events = 0, []
    for i, (status, j, k, s) in enumerate(states):
        if status in ((1, 0), (0, 1)):
            test = status[0]
            before = states[i-1][0][test]
            after = states[(i+1) % len(states)][0][test]
            assert before * after == -1
            events.append((status, j, k, s, after))
            if status == (1, 0):
                winding += after
        if status == (1, 1):
            assert j in (0, 3)
    return winding, events


A, D, M, N, E = (0, 0), (-2, -1), (-F(1, 4), -F(3, 8)), (-F(1, 4), -1), (2, -1)
V = (A, D, M, N, E)


def test_pentagon():
    verify(V)
    assert loop(V) == (1, [
        ((1, 0), 0, 0, F(16, 19), 1),
        ((0, 1), 0, 1, F(1, 5), -1),
    ])
    b, u, q, p = tuple((F(x, 28), F(y, 28))
                       for x, y in ((-7, -19), (11, -28), (20, -10), (2, -1)))
    assert b != u and predictions(b, u) == (p, q)
    assert all(sign(z, edges(V)) == 0 for z in (b, u, q, p))
    assert A not in (b, u, q, p)


if __name__ == "__main__":
    test_pentagon()
    print("Pentagon verified")
