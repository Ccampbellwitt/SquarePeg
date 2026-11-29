"""Exact certificates recovered from the research archive, rebuilt on the package.

Each function recomputes one archived experiment with :mod:`square_peg.squares` or
:mod:`square_peg.winding` and returns the numbers the archive reported, so tests,
slides and the website all show the same values. These are checks of particular
examples, not proofs of the general statements they illustrate.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q

from .detector import archive_detector
from .geometry import P, Point, is_simple_arc
from .squares import SquareSearch, enumerate_squares
from .winding import corner_decomposition, knotted_loop, two_point_winding

# ---------------------------------------------------------------------------
# Long-arc cancellation (archive/recovered/square_peg_long_arc_certificate.py)
# ---------------------------------------------------------------------------

LONG_ARC_VERTICES: list[tuple[int, int]] = [
    (1971, 169), (1223, 791), (-170, 996), (-1473, 676),
    (-2000, 0), (-1473, -676), (-170, -996),
    (1223, -791), (1971, -169),
]

FOUR_SQUARE_DETOUR: list[tuple[int, int]] = [
    (1971, 10000), (1971, 169), (1320, 1063), (-58, 714), (-1469, 604),
    (-2108, 1), (-1531, -472), (-352, -1016), (1497, -660),
    (1971, -169), (1971, -10000),
]


def long_detour(scale: Q = Q(1), changes: dict[int, tuple[int, int]] | None = None) -> list[Point]:
    """A straight-ended arc: a vertical line with a 9-vertex detour scaled by ``scale``."""
    changes = changes or {}
    verts = [changes.get(i, p) for i, p in enumerate(LONG_ARC_VERTICES)]
    pts = [(Q(1971), Q(10000))]
    pts += [(Q(1971) + scale * (x - 1971), scale * Q(y)) for x, y in verts]
    pts += [(Q(1971), Q(-10000))]
    return pts


@dataclass(frozen=True)
class LongArcCase:
    title: str
    vertices: list[Point]
    expected_squares: int


def long_arc_cases() -> list[LongArcCase]:
    cases = [LongArcCase(f"Symmetric detour, scale {lam}", long_detour(lam), 2) for lam in (Q(1), Q(1, 10), Q(1, 100))]
    cases.append(LongArcCase("Asymmetric detour (two squares)", long_detour(changes={1: (1101, 720), 4: (-1977, 23), 7: (1300, -807)}), 2))
    cases.append(LongArcCase("Asymmetric detour (four squares)", [P(x, y) for x, y in FOUR_SQUARE_DETOUR], 4))
    return cases


def long_arc_search(vertices: list[Point]) -> SquareSearch:
    if not is_simple_arc(vertices):
        raise ValueError("arc is not simple")
    return enumerate_squares(vertices, closed=False, detector=archive_detector)


# ---------------------------------------------------------------------------
# Round 370: local corner degrees and the needle scale transition
# ---------------------------------------------------------------------------

ORDINARY_TRIANGLE = [P(0, 0), P(2, 0), P(Q(7, 4), 1)]
NEEDLE_TRIANGLE = [P(0, 0), P(2, 0), P(Q(1999, 1000), Q(1, 1000))]

CORNER_CASES = [
    ("ordinary triangle", ORDINARY_TRIANGLE, Q(1, 20), 4),
    ("ordinary triangle", ORDINARY_TRIANGLE, Q(1, 1000), 4),
    ("needle triangle", NEEDLE_TRIANGLE, Q(1, 100000), 4000),
    ("needle triangle", NEEDLE_TRIANGLE, Q(1, 1000000), 4000),
]

#: (delta, full winding) for the needle triangle, as certified in Round 370.
NEEDLE_TRANSITION = [(Q(1, 1000), 2), (Q(1, 2000), 1), (Q(1, 3000), 0)]


def corner_degrees() -> list[dict]:
    out = []
    for name, poly, delta, collar in CORNER_CASES:
        d = corner_decomposition(poly, delta, collar)
        d["name"] = name
        out.append(d)
    return out


def needle_transition() -> list[tuple[Q, int, int]]:
    """``(delta, winding, number of exact knots)`` across the needle's scale transition."""
    rows = []
    for delta, _ in NEEDLE_TRANSITION:
        ts, pts = knotted_loop(NEEDLE_TRIANGLE, delta)
        rows.append((delta, two_point_winding(NEEDLE_TRIANGLE, delta).degree, len(ts)))
    return rows


# ---------------------------------------------------------------------------
# Rounds 370--373: relative winding table (square_peg_round370_373_exact_winding.csv)
# ---------------------------------------------------------------------------

RELATIVE_FAMILIES = {
    "moderately_sharp_triangle": ORDINARY_TRIANGLE,
    "very_thin_triangle": NEEDLE_TRIANGLE,
}
RELATIVE_SCALES = [Q(1, 20), Q(1, 200), Q(1, 1000), Q(1, 2000), Q(1, 3000), Q(1, 10000)]


def relative_winding_rows() -> list[dict]:
    """Rows of the archived exact-winding CSV, recomputed."""
    rows = []
    for name, poly in RELATIVE_FAMILIES.items():
        for delta in RELATIVE_SCALES:
            w = two_point_winding(poly, delta)
            rows.append({
                "curve": name,
                "delta": str(delta),
                "winding": w.degree,
                "exact_piecewise_segments": w.segments,
                "oriented_ray_crossings": w.crossings,
                "chosen_ray_slope": str(w.ray_slope),
                "boundary_zero_excluded": "YES",
            })
    return rows


def certified_degree_changes() -> list[tuple[str, str, int]]:
    """2D degree ``w(lower) - w(upper)`` on the strips where the needle's winding drops."""
    look = {(r["curve"], r["delta"]): r["winding"] for r in relative_winding_rows()}
    return [
        (lo, hi, look["very_thin_triangle", lo] - look["very_thin_triangle", hi])
        for lo, hi in (("1/3000", "1/2000"), ("1/2000", "1/1000"))
    ]
