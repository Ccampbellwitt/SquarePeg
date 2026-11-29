"""Exact inscribed squares of rational polygons."""

from fractions import Fraction as Q

import pytest

from square_peg import P, enumerate_squares, inscribed_squares, is_square, largest_square
from square_peg.geometry import on_segment


def on_boundary(poly, p):
    n = len(poly)
    return any(on_segment(poly[i], poly[(i + 1) % n], p) for i in range(n))


@pytest.mark.parametrize(
    "poly, expected",
    [
        ([P(0, 0), P(4, 0), P(2, 3)], 3),  # acute triangle: one square on each side
        ([P(0, 0), P(10, 0), P(2, 1)], 1),  # obtuse triangle: only on the longest side
        ([P(0, 0), P(4, 0), P(0, 4)], 2),  # right triangle: two (one at the right angle)
    ],
)
def test_triangle_square_counts(poly, expected):
    squares = inscribed_squares(poly)
    assert len(squares) == expected
    for s in squares:
        assert is_square(s.points)
        assert all(on_boundary(poly, p) for p in s.points)


def test_orientation_does_not_matter():
    tri = [P(0, 0), P(4, 0), P(2, 3)]
    a = {frozenset(s.points) for s in inscribed_squares(tri)}
    b = {frozenset(s.points) for s in inscribed_squares(tri[::-1])}
    assert a == b


def test_acute_triangle_squares_are_exact():
    sides = sorted(s.side_sq for s in inscribed_squares([P(0, 0), P(4, 0), P(2, 3)]))
    # base 4, height 3: square on the base has side 4*3/(4+3) = 12/7
    assert sides[0] == Q(144, 49)
    assert sides[1] == sides[2] == Q(1872, 625)


def test_indices_of_transverse_squares():
    search = enumerate_squares([P(0, 0), P(4, 0), P(2, 3)])
    assert sorted(search.indices) == [-1, -1, 1]
    assert search.degenerate_cells == 0


def test_parallelogram_reports_degenerate_family():
    # Two corners on each of two parallel edges: a sliding family lives in a singular cell.
    search = enumerate_squares([P(0, 0), P(5, 1), P(4, 4), P(-1, 3)])
    assert search.degenerate_cells > 0
    assert all(s.index is None for s in search.squares)


def test_largest_square():
    s = largest_square([P(0, 0), P(4, 0), P(2, 3)])
    assert s.side_sq == Q(1872, 625)
