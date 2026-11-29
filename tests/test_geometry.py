from fractions import Fraction as Q

from square_peg.geometry import P, ensure_ccw, is_ccw, is_simple_arc, is_simple_polygon, polygon_point, segments_intersect


def test_orientation_and_ccw():
    tri = [P(0, 0), P(1, 0), P(0, 1)]
    assert is_ccw(tri) and not is_ccw(tri[::-1])
    assert ensure_ccw(tri[::-1]) == tri


def test_simple_polygons():
    assert is_simple_polygon([P(0, 0), P(4, 0), P(4, 4), P(0, 4)])
    assert not is_simple_polygon([P(0, 0), P(4, 4), P(4, 0), P(0, 4)])  # bow tie
    assert not is_simple_polygon([P(0, 0), P(2, 0), P(4, 0)])  # flat
    assert not is_simple_polygon([P(0, 0), P(4, 0), P(2, 0), P(2, 3)])  # backtracks


def test_simple_arc_and_intersections():
    assert is_simple_arc([P(0, 0), P(1, 0), P(1, 1)])
    assert not is_simple_arc([P(0, 0), P(2, 0), P(1, 0)])
    assert segments_intersect(P(0, 0), P(2, 2), P(0, 2), P(2, 0))
    assert segments_intersect(P(0, 0), P(2, 0), P(1, 0), P(1, 5))  # touching
    assert not segments_intersect(P(0, 0), P(1, 0), P(0, 1), P(1, 1))


def test_polygon_point_is_periodic():
    sq = [P(0, 0), P(2, 0), P(2, 2), P(0, 2)]
    assert polygon_point(sq, Q(1, 2)) == P(1, 0)
    assert polygon_point(sq, Q(9, 2)) == P(1, 0)
    assert polygon_point(sq, 3) == P(0, 2)
