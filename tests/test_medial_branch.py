"""Exact regression cases for the medial-branch estimates."""

from fractions import Fraction as F
from itertools import permutations


def test_nearly_sharp_sector_clearance():
    # Scalar data a=ρ=1, c=4, d=3/√2. At the wall of the nearest
    # disk sin(η−t)=(4√2−√23)/(5√17). The loss can be positive in
    # these inequalities. No degree or Jordan hypothesis here.
    k, s, w = F(141421, 100000), F(479583, 100000), F(412310, 100000)
    e = F(1, 100000)
    for m, lo in [(2, k), (23, s), (17, w)]:
        assert lo**2 < m < (lo + e)**2
    assert F(1, 24) < (4*k - (s + e)) / (5*(w + e))
    assert (4*(k + e) - s) / (5*w) < F(1, 23)
    for i in range(101):
        u = F(i, 100)
        margin = (1+u)*(F(241, 100)+u-u**2)-23*u*(1-u)**2
        assert margin == ((24*(1-u)+F(226, 25))*(u-F(27, 100))**2
                          + F(3, 2500)*u + F(173, 125000))
        assert margin > 0


def test_two_cut_identity():
    def inside(x, p, q):
        return 0 < (x-p) % 4 < (q-p) % 4

    for b, c, p, q in permutations(range(4)):
        assert (inside(b, p, q) != inside(c, p, q)) == (
            inside(p, b, c) != inside(q, b, c))


def test_reflex_aperture_needs_the_record_correction():
    # Two points on the unit circle with a large CCW reflex opening.
    x, y = F(4, 5), -F(3, 5)
    assert x*x + y*y == 1
    assert y < 0
    assert (1-x)**2 + y*y == F(2, 5) < 1
