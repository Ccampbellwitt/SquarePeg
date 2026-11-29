"""The Python detector matches the Lean definitions in Geometry.lean / SideLength.lean."""

from fractions import Fraction as Q
from itertools import product

from square_peg.detector import (
    archive_detector,
    corners,
    detector,
    dist_sq,
    is_square,
    side_sq,
    square_parameters,
)

SAMPLES = [Q(n, d) for n, d in product((-3, -1, 0, 2, 5), (1, 3))]


def test_square_detector_vanishes_on_parametrized_squares():
    # Lean: square_detector_{Ax,Ay,Bx,By}_zero
    for a, b, u, v in product(SAMPLES[:4], SAMPLES[2:6], SAMPLES[::3], SAMPLES[1::3]):
        assert detector(corners(a, b, u, v)) == (0, 0, 0, 0)
        assert archive_detector(corners(a, b, u, v)) == (0, 0, 0, 0)


def test_side_and_diagonal_lengths():
    # Lean: side01_sq ... side30_sq, diagonal02_sq, diagonal13_sq
    for a, b, u, v in product(SAMPLES[:3], SAMPLES[:3], SAMPLES, SAMPLES[::2]):
        p0, p1, p2, p3 = corners(a, b, u, v)
        s = side_sq(u, v)
        assert dist_sq(p0, p1) == dist_sq(p1, p2) == dist_sq(p2, p3) == dist_sq(p3, p0) == s
        assert dist_sq(p0, p2) == dist_sq(p1, p3) == 2 * s


def test_side_sq_zero_iff_collapse():
    # Lean: sideSq_eq_zero_iff
    for u, v in product(SAMPLES, SAMPLES):
        assert (side_sq(u, v) == 0) == (u == 0 and v == 0)


def test_detector_rejects_non_squares():
    rect = [(0, 0), (2, 0), (2, 1), (0, 1)]
    rhombus = [(0, 0), (2, 1), (3, 3), (1, 2)]
    assert not is_square(rect) and not is_square(rhombus)
    assert is_square([(0, 0), (1, 0), (1, 1), (0, 1)])
    assert not is_square([(0, 0), (0, 1), (1, 1), (1, 0)])  # clockwise order


def test_square_parameters_roundtrip():
    pts = corners(Q(1), Q(2), Q(3, 4), Q(-1, 5))
    assert corners(*square_parameters(pts)) == pts
