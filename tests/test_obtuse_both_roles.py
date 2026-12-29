"""Exact examples with full passages for both orders of the base."""
from fractions import Fraction as F

from test_obtuse_apex import edges, loop, predictions, sign, verify


def test_both_roles():
    v = tuple((F(x, 40), F(y, 40)) for x, y in [
        (0, 0), (-80, -40), (-10, -15), (-15, -40), (15, -40),
        (10, -15), (18, -23), (11, -18), (16, -40), (80, -40),
    ])
    verify(v)
    assert loop(v) == (1, [
        ((1, 0), 0, 0, F(16, 19), 1),
        ((0, 1), 0, 1, F(1, 3), -1),
        ((1, 0), 3, 3, F(2, 3), 1),
        ((0, 1), 3, 4, F(15, 16), -1),
        ((0, 1), 3, 5, F(1, 12), 1),
        ((1, 0), 3, 6, F(1, 3), -1),
    ])

    b, u, q, p = tuple((F(x, 16), F(y, 16))
                       for x, y in ((5, -16), (14, -16), (14, -7), (5, -7)))
    assert b != u and predictions(b, u) == (p, q)
    assert all(sign(z, edges(v)) == 0 for z in (b, u, q, p))

    # Let the leftmost part run along the base before the first fold.
    # The modified polygon satisfies the two global slope bounds as well.
    v = v[:2] + ((-F(3, 2), -1),) + v[2:]
    verify(v)
    assert loop(v) == (1, [
        ((1, 0), 0, 1, F(4, 5), 1),
        ((0, 1), 0, 2, F(1, 3), -1),
        ((1, 0), 3, 4, F(2, 3), 1),
        ((0, 1), 3, 5, F(15, 16), -1),
        ((0, 1), 3, 6, F(1, 12), 1),
        ((1, 0), 3, 7, F(1, 3), -1),
    ])
    assert all(sign(z, edges(v)) == 0 for z in (b, u, q, p))
    # Check the slanted cut on each segment of the opposite arm.
    # At x=±3/2 the top has height 1/4 above the base.
    for a, c in zip(v[1:-1], v[2:]):
        for side in (1, -1):
            # In fact each whole segment is behind the cut or below slope 1/7.
            assert (all(side*x + 1 + y <= F(3, 2) for x, y in (a, c)) or
                    all(7*(1+y) <= 2-side*x for x, y in (a, c)))


if __name__ == "__main__":
    test_both_roles()
    print("Both fixed-apex orientations verified")
