"""Exact endpoint enclosures for §4 of the December 16 spiral test.

Use rational Taylor polynomials with explicit tails. The reduction from
the two arcs to these eight intervals is in the accompanying paper.
"""

from fractions import Fraction as Q
from itertools import product
from math import factorial


def odd_series(x, alternating):
    """atan or atanh on [-3/5, 3/5], through degree 39."""
    assert abs(x) <= Q(3, 5)
    seed = -x * x if alternating else x * x
    return sum(x * seed**n / (2 * n + 1) for n in range(20))


def rounded(x):
    return Q(round(x * 10**12), 10**12)


def test_spiral_phase_bounds():
    err = Q(1, 10**10)
    r = Q(3, 5)
    assert 2 * r**41 / (41 * (1 - r * r)) + Q(1, 10**12) < err
    # Machin's formula and log(2) = 2 atanh(1/3).
    pi = rounded(16 * odd_series(Q(1, 5), True) - 4 * odd_series(Q(1, 239), True))
    log2 = 2 * odd_series(Q(1, 3), False)
    assert Q("3.1415926") < pi - 20 * err < pi + 20 * err < Q("3.1415927")
    k_min, k_max = Q("8.49"), Q("9.64")
    assert k_min < 15 * (pi - 20 * err) / (8 * (log2 + err))
    assert 17 * (pi + 20 * err) / (8 * (log2 - err)) < k_max

    bounds = {
        2: ((36, 43), (-59, -49)),
        5: ((72, 84), (-193, -165)),
        37: ((-136, -114), (-39, -26)),
        39: ((-87, -68), (-69, -53)),
    }
    # Taylor errors plus input error by derivative bounds of one.
    assert Q(4, 5) ** 17 / factorial(17) < err
    error = 42 * err
    for n, ranges in bounds.items():
        reduced = (n if n <= 5 else n - 40) * pi / 20
        assert abs(reduced) < Q(4, 5)
        sin = rounded(sum((-1) ** i * reduced ** (2*i+1) / factorial(2*i+1) for i in range(8)))
        cos = rounded(sum((-1) ** i * reduced ** (2*i) / factorial(2*i) for i in range(9)))
        assert cos > error
        radii = []
        for k, margin in [(k_min, -error), (k_max, error)]:
            x = -n * pi / (20 * k)
            assert -Q(4, 5) < x < 0
            radii.append(rounded(sum(x**i / factorial(i) for i in range(17))) + margin)
        assert abs(sin) + error < radii[0] < radii[1] < 1
        for j, (lo, hi) in zip((1, -1), ranges):
            # The quarter turn cancels after the atan addition formula.
            # Both expressions are monotone in a for a > |sin(theta)|.
            logs, angles = [], []
            for a, ds, dc in product(radii, (-error, error), (-error, error)):
                den = 1 + j * a * (sin + ds)
                assert den > 0
                x = (1 + a*a + 2*j*a*(sin + ds)) / 2
                y = a * (cos + dc) / den
                assert x > 0 and y > 0
                logs.append(2 * odd_series((x - 1) / (x + 1), False))
                angles.append(-j * odd_series((y - 1) / (y + 1), True))
            for angle, log, k, p in product(
                (min(angles) - err, max(angles) + err),
                (min(logs) - err, max(logs) + err),
                (k_min, k_max),
                (pi - 20*err, pi + 20*err),
            ):
                assert lo < 100 * (angle + k * log / 2) / p < hi
