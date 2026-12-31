"""Outward integer checks of both gap faces in docs/ordered-observers.md."""
from collections import Counter

from spiral_intervals import ONE, S, norm
from test_angle_lifts import around_q, prediction, theta, vertex
from test_spiral_closure import triangle_data
from test_spiral_degrees import roots

R = (0, 0, 0), (0, 0, 1)
T = (-1, 1, 0), (0, 1, 0)


def reflected(v):
    return v[0], v[2], v[1]


def model_row(num, opening):
    lower = []
    total = 0
    for start, j, inside, other, sign, b, a, c, hit in roots(num, 1, "diagonal"):
        total += 1
        vb, va = vertex(b, opening), vertex(a, opening)
        side2 = norm((vb[0]-va[0], vb[1]-va[1]))
        # Before any filter. Both observers have radius below 12 sides.
        assert a[0].b < 100*side2.a and b[0].b < 121*side2.a
        if other or bool(j) == inside:
            continue
        v, mid = triangle_data(start, j, inside, b, a, c, hit)
        n = tuple(int(i == mid)-k for i, k in enumerate(v))
        if n not in (R[0], T[0], reflected(T[0])):
            continue
        y, q2 = prediction(b, c, opening)
        z = (around_q(b, c, -90, y, q2, opening),
             around_q(c, a, 45, y, q2, opening),
             around_q(a, b, 45, y, q2, opening))
        # Reflection with parameter reversal interchanges B and C.
        assert (reflected(n), reflected(z)) not in (R, T)
        if (n, z) not in (R, T):
            continue
        # j=0 here would mean an upper-face hit of G.
        assert j == 1 and not inside
        if (n, z) == R:
            u = theta(b, opening)-y
            assert b[1] == c[1] == 1
            assert a[0].b < b[0].a and c[0].b < b[0].a and b[0].b < q2.a
            assert 270*S < u.a <= u.b < 360*S
            color = 1
        else:
            color = 2
        lower.append((-start-ONE, color*sign))
    lower.sort(key=lambda entry: entry[0].a)
    assert all(u[0].b < v[0].a for u, v in zip(lower, lower[1:]))
    return total, [k for _, k in lower]


def test_ordered_observers():
    for num, opening, count, expected in [
        (4, 216, 164, (5, 4, 10, 11)),
        (13, 243, 154, (5, 6, 10, 9)),
        (3, 252, 148, (5, 6, 8, 7)),
    ]:
        total, row = model_row(num, opening)
        assert count == total
        hits = Counter(row)
        assert tuple(hits[k] for k in (1, -1, 2, -2)) == expected
        colors = list(map(abs, row))
        assert colors == sorted(colors)
        assert colors.count(1) % 2 == colors.count(2) % 2 == 1
        x = 0
        for k in colors:
            x = -x if k == 1 else 2-x
        assert x == 2
        print(opening, count, expected, "translation", x)


if __name__ == "__main__":
    test_ordered_observers()
