"""Exact planar geometry over the rationals.

Points are pairs of :class:`fractions.Fraction`. Nothing here uses floating point,
so every predicate (orientation, intersection, simplicity) is decided exactly.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from typing import Iterable, Sequence

Number = Fraction | int
Point = tuple[Fraction, Fraction]


def P(x: Number | str | float, y: Number | str | float) -> Point:
    """Build an exact point. Floats are converted exactly (``Fraction(0.1)`` is not 1/10)."""
    return (Fraction(x), Fraction(y))


def as_points(coords: Iterable[Sequence[Number | str | float]]) -> list[Point]:
    return [P(x, y) for x, y in coords]


def add(u: Point, v: Point) -> Point:
    return (u[0] + v[0], u[1] + v[1])


def sub(u: Point, v: Point) -> Point:
    return (u[0] - v[0], u[1] - v[1])


def scale(c: Number, u: Point) -> Point:
    return (c * u[0], c * u[1])


def rot90(u: Point) -> Point:
    """Counterclockwise quarter turn ``J(x, y) = (-y, x)``."""
    return (-u[1], u[0])


def cross(u: Point, v: Point) -> Fraction:
    return u[0] * v[1] - u[1] * v[0]


def dot(u: Point, v: Point) -> Fraction:
    return u[0] * v[0] + u[1] * v[1]


def orient(a: Point, b: Point, c: Point) -> Fraction:
    """Twice the signed area of triangle ``abc`` (positive when counterclockwise)."""
    return cross(sub(b, a), sub(c, a))


def signed_area2(poly: Sequence[Point]) -> Fraction:
    """Twice the signed area of a closed polygon (shoelace formula)."""
    n = len(poly)
    return sum((cross(poly[i], poly[(i + 1) % n]) for i in range(n)), Fraction(0))


def is_ccw(poly: Sequence[Point]) -> bool:
    return signed_area2(poly) > 0


def ensure_ccw(poly: Sequence[Point]) -> list[Point]:
    poly = list(poly)
    return poly if is_ccw(poly) else poly[::-1]


def on_segment(a: Point, b: Point, p: Point) -> bool:
    return orient(a, b, p) == 0 and all(min(a[j], b[j]) <= p[j] <= max(a[j], b[j]) for j in range(2))


def segments_intersect(a: Point, b: Point, c: Point, d: Point) -> bool:
    """Closed segments ``ab`` and ``cd`` meet (touching counts)."""
    o = [orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b)]
    if (o[0] > 0 > o[1] or o[0] < 0 < o[1]) and (o[2] > 0 > o[3] or o[2] < 0 < o[3]):
        return True
    return (
        (o[0] == 0 and on_segment(a, b, c))
        or (o[1] == 0 and on_segment(a, b, d))
        or (o[2] == 0 and on_segment(c, d, a))
        or (o[3] == 0 and on_segment(c, d, b))
    )


def is_simple_arc(verts: Sequence[Point]) -> bool:
    """An open polygonal arc ``v0 v1 ... vk`` has no self-intersection."""
    if any(verts[i] == verts[i + 1] for i in range(len(verts) - 1)):
        return False
    segs = list(zip(verts[:-1], verts[1:]))
    for i, j in combinations(range(len(segs)), 2):
        if j == i + 1:
            # adjacent segments may only share their common endpoint
            a, b = segs[i]
            _, d = segs[j]
            if orient(a, b, d) == 0 and dot(sub(b, a), sub(d, b)) < 0:
                return False
            continue
        if segments_intersect(*segs[i], *segs[j]):
            return False
    return True


def is_simple_polygon(poly: Sequence[Point]) -> bool:
    """A closed polygon is a Jordan polygon (no repeated vertices, no crossings)."""
    n = len(poly)
    if n < 3 or len(set(poly)) != n or signed_area2(poly) == 0:
        return False
    segs = [(poly[i], poly[(i + 1) % n]) for i in range(n)]
    for i, j in combinations(range(n), 2):
        if j == i + 1 or (i == 0 and j == n - 1):
            a, b = segs[i] if j == i + 1 else segs[j]
            _, d = segs[j] if j == i + 1 else segs[i]
            if orient(a, b, d) == 0 and dot(sub(b, a), sub(d, b)) < 0:
                return False
            continue
        if segments_intersect(*segs[i], *segs[j]):
            return False
    return True


def polygon_point(poly: Sequence[Point], t: Fraction) -> Point:
    """Point at parameter ``t`` of the closed polygon, one unit of ``t`` per edge."""
    m = len(poly)
    t = Fraction(t) % m
    i = int(t)
    lam = t - i
    return add(scale(1 - lam, poly[i]), scale(lam, poly[(i + 1) % m]))
