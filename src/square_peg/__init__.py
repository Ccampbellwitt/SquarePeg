"""Exact computational tools for the Square Peg (Toeplitz) problem.

The package mirrors the Lean definitions in ``SquarePeg/Geometry.lean`` and
``SquarePeg/SideLength.lean`` (:mod:`square_peg.detector`), finds inscribed squares
of rational polygons exactly (:mod:`square_peg.squares`), computes the two-point
winding map of convex polygons exactly (:mod:`square_peg.winding`), and rebuilds
the recovered research certificates (:mod:`square_peg.certificates`,
:mod:`square_peg.archive`).

Nothing here proves the conjecture: these are exact checks of particular curves.
"""

from .detector import (
    archive_detector,
    corners,
    detector,
    dist_sq,
    is_square,
    side_sq,
    square_parameters,
)
from .geometry import P, as_points, ensure_ccw, is_ccw, is_simple_arc, is_simple_polygon, polygon_point
from .squares import InscribedSquare, SquareSearch, enumerate_squares, inscribed_squares, largest_square
from .winding import Winding, corner_decomposition, exact_winding, knotted_loop, two_point_map, two_point_winding

__version__ = "0.1.0"

__all__ = [
    "P", "as_points", "ensure_ccw", "is_ccw", "is_simple_arc", "is_simple_polygon", "polygon_point",
    "archive_detector", "corners", "detector", "dist_sq", "is_square", "side_sq", "square_parameters",
    "InscribedSquare", "SquareSearch", "enumerate_squares", "inscribed_squares", "largest_square",
    "Winding", "corner_decomposition", "exact_winding", "knotted_loop", "two_point_map", "two_point_winding",
]
