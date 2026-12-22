"""Exact algebra in the angular-transfer note, independent of Jordan topology."""

import pytest

s = pytest.importorskip("sympy")


def _nonnegative(expr, var, lo, hi):
    """Check a rational inequality by quadratic extrema on a closed interval."""
    numerator, denominator = s.fraction(s.cancel(expr))
    for poly, strict in [(numerator, False), (denominator, True)]:
        assert s.degree(poly, var) <= 2
        candidates = [lo, hi] + [
            c for c in s.solve(s.diff(poly, var), var) if min(lo, hi) < c < max(lo, hi)
        ]
        least = min(poly.subs(var, c) for c in candidates)
        assert least > 0 if strict else least >= 0


def test_pentagon_spanning_path():
    """Check the whole path segment by segment, including both joins and the tip."""
    q, t, x = s.symbols("q t x", real=True)
    third = s.Rational(1, 3)
    switch = s.Rational(3, 5)
    u = 2 / (1 + q)
    u0, u1 = 2 - x / 3, 3 * (3 - x) / 4
    pieces = [
        (q, 1, 0, (-2, 1 - u), (u, -q * u)),
        (t, 0, third, (-2 + 6 * t, -1), (2, 2 * t)),
        (x, 0, switch, (x, -1 + x / 3), (u0, u0 / 3)),
        (x, switch, 3, (x, -1 + x / 3), (u1, u1 / 3)),
    ]
    cap = s.Rational(40, 9)
    last = (-2, 0, -1, -1, -1, 1)
    attained = False
    for var, lo, hi, (a, b), (i, j) in pieces:
        vertices = [(a, b), (a + i, b + j), (a - j, b + i)]
        start, stop = [
            tuple(s.simplify(s.sympify(c).subs(var, z)) for point in vertices for c in point)
            for z in (lo, hi)
        ]
        assert last == start
        last = stop
        for px, py in vertices:
            slack = [px + 2, py + 1, 1 - py, 3 - px - 3 * py, 3 - px + 3 * py]
            assert any(s.cancel(value) == 0 for value in slack)
            for value in slack:
                _nonnegative(value, var, lo, hi)
        difference = cap - i**2 - j**2
        _nonnegative(difference, var, lo, hi)
        attained |= difference.subs(var, hi) == 0
    assert attained and last == (3, 0, 3, 0, 3, 0)
    assert s.expand((x + third)**2 + (1 - x/3)**2 - s.Rational(10, 9) * (1 + x**2)) == 0


def test_midpoint_and_lens():
    a, b, v = s.symbols("a b v", real=True)
    half = s.Rational(1, 2)
    assert s.expand((a+b-1)**2 + (a-b)**2 - 2*((a-half)**2 + (b-half)**2)) == 0
    for turn in (s.I, -s.I):
        midpoint = (1 + turn) * v / 2
        assert s.expand(midpoint - turn * (-midpoint) - turn * v) == 0
        assert s.expand(midpoint - turn * (v-midpoint)) == 0
