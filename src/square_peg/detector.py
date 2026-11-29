"""The algebraic square detector, mirroring ``SquarePeg/Geometry.lean`` and ``SideLength.lean``.

A square is parametrized by a base vertex ``(a, b)`` and a side vector ``(u, v)``;
its corners, in counterclockwise order, are

    vertex0 = (a, b)            vertex1 = (a + u, b + v)
    vertex2 = (a + u - v, b + v + u)
    vertex3 = (a - v, b + u)

Four points ``p0 p1 p2 p3`` form a counterclockwise square (possibly of size zero)
exactly when the four detector coordinates vanish. The Lean names are recorded in
``data/results.yml`` and checked by ``tests/test_registry.py``.
"""

from __future__ import annotations

from typing import Sequence

from .geometry import Point


def vertex0(a, b, u, v) -> tuple:
    return (a, b)


def vertex1(a, b, u, v) -> tuple:
    return (a + u, b + v)


def vertex2(a, b, u, v) -> tuple:
    return (a + u - v, b + v + u)


def vertex3(a, b, u, v) -> tuple:
    return (a - v, b + u)


def corners(a, b, u, v) -> tuple[tuple, tuple, tuple, tuple]:
    """All four corners of the parametrized square (Lean ``corner0`` ... ``corner3``)."""
    return vertex0(a, b, u, v), vertex1(a, b, u, v), vertex2(a, b, u, v), vertex3(a, b, u, v)


def detector_ax(p0, p1, p2, p3):
    """Lean ``detectorAx``: the diagonals share an x-midpoint."""
    return p0[0] + p2[0] - p1[0] - p3[0]


def detector_ay(p0, p1, p2, p3):
    """Lean ``detectorAy``: the diagonals share a y-midpoint."""
    return p0[1] + p2[1] - p1[1] - p3[1]


def detector_bx(p0, p1, p2, p3):
    """Lean ``detectorBx``: x-part of ``p2 - p0 = -J(p3 - p1)``."""
    return p2[0] - p0[0] - (p3[1] - p1[1])


def detector_by(p0, p1, p2, p3):
    """Lean ``detectorBy``: y-part of ``p2 - p0 = -J(p3 - p1)``."""
    return p2[1] - p0[1] + (p3[0] - p1[0])


def detector(pts: Sequence[Point]) -> tuple:
    """The four detector coordinates ``(Ax, Ay, Bx, By)`` of a quadruple of points."""
    return (detector_ax(*pts), detector_ay(*pts), detector_bx(*pts), detector_by(*pts))


def archive_detector(pts: Sequence[Point]) -> tuple:
    """The detector used in the recovered long-arc certificate (``b-a = c-d``, ``c-b = J(b-a)``).

    It has the same zero set as :func:`detector` and is kept so the archived
    certificate can be reproduced number for number.
    """
    a, b, c, d = pts
    return (
        b[0] - a[0] + d[0] - c[0],
        b[1] - a[1] + d[1] - c[1],
        c[0] - b[0] + b[1] - a[1],
        c[1] - b[1] - b[0] + a[0],
    )


def dist_sq(p, q):
    """Lean ``distSq``."""
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def side_sq(u, v):
    """Lean ``sideSq``: squared side length ``u^2 + v^2``."""
    return u**2 + v**2


def is_square(pts: Sequence[Point]) -> bool:
    """``pts`` is a nondegenerate counterclockwise square."""
    return all(x == 0 for x in detector(pts)) and pts[0] != pts[1]


def square_parameters(pts: Sequence[Point]) -> tuple:
    """Inverse of :func:`corners`: ``(a, b, u, v)`` from the first two corners."""
    (a, b), (x1, y1) = pts[0], pts[1]
    return (a, b, x1 - a, y1 - b)
