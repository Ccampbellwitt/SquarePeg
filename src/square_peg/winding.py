"""Exact two-point-map winding for convex rational polygons (Rounds 370--373).

For a positively oriented Jordan curve ``gamma`` and chord parameter ``delta``,

    a = gamma(t),  b = gamma(t + delta),
    c = a + J(b - a),  d = b + J(b - a),
    G(t, delta) = (f(c), f(d)),

where ``f`` is negative inside, zero on, and positive outside the curve. ``G = 0``
exactly when ``a, b, d, c`` is an inscribed square. For a convex polygon, ``f`` is
the maximum of the edge half-plane functions, so ``t -> G(t, delta)`` is piecewise
affine and its winding about the origin can be computed exactly: find every knot
where an edge, a corner or the active half-plane changes, then count oriented
crossings of a rational ray. Nothing is sampled or rounded.

Ported from ``archive/recovered/square_peg_round370_selfcontained_verifier.py`` and
``square_peg_round370_373_relative_winding.py``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Sequence

from .geometry import Point, add, cross, is_ccw, polygon_point, rot90, sub

RAY_SLOPES = (Fraction(0), Fraction(1, 11), Fraction(1, 7), Fraction(1, 3), Fraction(2, 5), Fraction(1), Fraction(-1, 3))


def completion(poly: Sequence[Point], t: Fraction, delta: Fraction) -> tuple[Point, Point]:
    """The two completed corners ``c, d`` of the square on the chord ``a b``."""
    a = polygon_point(poly, t)
    b = polygon_point(poly, t + delta)
    v = rot90(sub(b, a))
    return add(a, v), add(b, v)


def halfplane_values(poly: Sequence[Point], z: Point) -> list[Fraction]:
    """Edge functions of a convex CCW polygon: all negative exactly in the interior."""
    n = len(poly)
    return [-cross(sub(poly[(i + 1) % n], poly[i]), sub(z, poly[i])) for i in range(n)]


def defining_function(poly: Sequence[Point], z: Point) -> Fraction:
    return max(halfplane_values(poly, z))


def two_point_map(poly: Sequence[Point], t: Fraction, delta: Fraction) -> Point:
    """``G(t, delta) = (f(c), f(d))``."""
    c, d = completion(poly, t, delta)
    return defining_function(poly, c), defining_function(poly, d)


def knotted_loop(poly: Sequence[Point], delta: Fraction) -> tuple[list[Fraction], list[Point]]:
    """All knots of the piecewise-affine loop ``t -> G(t, delta)`` and their images."""
    m = len(poly)
    delta = Fraction(delta)
    if not (is_ccw(poly) and 0 < delta < 1):
        raise ValueError("need a counterclockwise polygon and 0 < delta < 1")
    base = sorted({Fraction(0), Fraction(m)} | {Fraction(i) for i in range(m)} | {(Fraction(i) - delta) % m for i in range(m)})
    knots = set(base)
    for lo, hi in zip(base[:-1], base[1:]):
        c0, d0 = completion(poly, lo, delta)
        c1, d1 = completion(poly, hi, delta)
        for z0, z1 in ((c0, c1), (d0, d1)):
            fl = halfplane_values(poly, z0)
            fr = halfplane_values(poly, z1)
            for i, j in combinations(range(m), 2):
                g0 = fl[i] - fl[j]
                g1 = fr[i] - fr[j]
                if g0 * g1 < 0:
                    knots.add(lo + (hi - lo) * (-g0) / (g1 - g0))
    ts = sorted(knots)
    pts = [two_point_map(poly, t, delta) for t in ts]
    assert pts[0] == pts[-1]
    return ts, pts


@dataclass(frozen=True)
class Winding:
    degree: int
    ray_slope: Fraction
    crossings: int
    segments: int


def exact_winding(pts: Sequence[Point]) -> Winding:
    """Winding number about 0 of a closed rational polygonal loop ``pts[0] == pts[-1]``.

    Raises ``ValueError`` if the loop passes through the origin (a square exists).
    """
    if pts[0] != pts[-1]:
        raise ValueError("loop is not closed")
    origin = (Fraction(0), Fraction(0))
    for i, (p, q) in enumerate(zip(pts[:-1], pts[1:])):
        if p == origin or q == origin:
            raise ValueError(f"loop vertex at the origin (segment {i})")
        if cross(p, q) == 0 and p[0] * q[0] + p[1] * q[1] < 0:
            raise ValueError(f"loop segment {i} passes through the origin")
    ray = next((s for s in RAY_SLOPES if all(p[1] - s * p[0] != 0 for p in pts[:-1])), None)
    if ray is None:
        raise ValueError("no admissible ray direction")
    degree = 0
    crossings = 0
    for p, q in zip(pts[:-1], pts[1:]):
        h0 = p[1] - ray * p[0]
        h1 = q[1] - ray * q[0]
        if h0 * h1 < 0:
            lam = -h0 / (h1 - h0)
            if p[0] + lam * (q[0] - p[0]) > 0:
                degree += 1 if h0 < 0 else -1
                crossings += 1
    return Winding(degree=degree, ray_slope=ray, crossings=crossings, segments=len(pts) - 1)


def two_point_winding(poly: Sequence[Point], delta: Fraction) -> Winding:
    """Exact winding of ``t -> G(t, delta)`` for a convex CCW rational polygon."""
    _, pts = knotted_loop(poly, delta)
    return exact_winding(pts)


def corner_decomposition(poly: Sequence[Point], delta: Fraction, collar: int) -> dict:
    """Split the winding into local degrees at each polygon corner (Round 370).

    Each corner gets a parameter collar of half-width ``collar * delta``. Outside
    the collars ``G`` must lie in the open negative quadrant; inside, the local arc
    is closed by a straight segment in that quadrant and its winding is the local
    degree. The local degrees must sum to the global winding.
    """
    n = len(poly)
    delta = Fraction(delta)
    half = delta * collar
    if not (delta > 0 and 2 * half < 1):
        raise ValueError("need 0 < 2 * collar * delta < 1")
    ts, vs = knotted_loop(poly, delta)
    local = []
    for i in range(n):
        lo, hi = Fraction(i) - half, Fraction(i) + half
        arc = [lo] + [t for t in ts if lo < t < hi] + [hi]
        if lo < 0:
            arc = [lo] + [t - n for t in ts if lo < t - n < hi] + [t for t in ts if lo < t < hi] + [hi]
        arc = sorted(set(arc))
        pts = [two_point_map(poly, t, delta) for t in arc]
        if not all(x < 0 for x in pts[0] + pts[-1]):
            raise AssertionError(f"collar endpoints of corner {i} are not in the negative quadrant")
        w = exact_winding(pts + [pts[0]])
        local.append({"corner": i, "local_degree": w.degree, "knots": len(pts), "endpoints": (pts[0], pts[-1])})
    boundary = set(ts)
    for i in range(n):
        boundary.add((Fraction(i) - half) % n)
        boundary.add((Fraction(i) + half) % n)
    for t in sorted(boundary):
        if all(min(abs(t - i), n - abs(t - i)) >= half for i in range(n)):
            if not all(x < 0 for x in two_point_map(poly, t, delta)):
                raise AssertionError(f"G leaves the negative quadrant outside the collars at t={t}")
    total = exact_winding(vs).degree
    if sum(x["local_degree"] for x in local) != total:
        raise AssertionError("local degrees do not sum to the global winding")
    return {"delta": delta, "collar": collar, "global_degree": total, "local": local, "global_knots": len(ts)}
