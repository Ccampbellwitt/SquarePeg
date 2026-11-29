"""Numbers and shapes shown in the Manim deck, computed live from ``square_peg``.

Everything on a slide that comes from mathematics is produced here, without
importing Manim, so ``tests/test_slides.py`` can check the deck against the
package, the archived certificates and the Lean sources even where Manim is not
installed.
"""

from __future__ import annotations

import re
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from square_peg import P, corners, detector, enumerate_squares, side_sq  # noqa: E402
from square_peg import certificates as cert  # noqa: E402
from square_peg.winding import knotted_loop  # noqa: E402

FloatPoint = tuple[float, float]


def to_float(points) -> list[FloatPoint]:
    return [(float(x), float(y)) for x, y in points]


def frac(q: Fraction) -> str:
    return str(q) if q.denominator != 1 else str(q.numerator)


# ---------------------------------------------------------------------------
# Detector slide (SquarePeg/Geometry.lean, SideLength.lean)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DetectorData:
    params: tuple[Fraction, Fraction, Fraction, Fraction]
    corners: list[FloatPoint]
    detector: tuple
    side_sq: Fraction


def detector_data() -> DetectorData:
    a, b, u, v = Fraction(0), Fraction(0), Fraction(2), Fraction(1)
    pts = corners(a, b, u, v)
    return DetectorData(params=(a, b, u, v), corners=to_float(pts), detector=detector(pts), side_sq=side_sq(u, v))


# ---------------------------------------------------------------------------
# Triangle slide: acute vs obtuse
# ---------------------------------------------------------------------------

ACUTE = [P(0, 0), P(4, 0), P(2, 3)]
OBTUSE = [P(0, 0), P(6, 0), P(1, 1)]


@dataclass(frozen=True)
class TriangleData:
    name: str
    polygon: list[FloatPoint]
    squares: list[list[FloatPoint]]
    side_sqs: list[Fraction]


def triangle_data() -> list[TriangleData]:
    out = []
    for name, poly in (("acute", ACUTE), ("obtuse", OBTUSE)):
        sq = enumerate_squares(poly).squares
        out.append(TriangleData(name, to_float(poly), [to_float(s.points) for s in sq], sorted(s.side_sq for s in sq)))
    return out


# ---------------------------------------------------------------------------
# Long-arc cancellation slide
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LongArcData:
    title: str
    arc: list[FloatPoint]
    squares: list[list[FloatPoint]]
    indices: tuple[int, ...]
    signed_total: int
    cells: int


def long_arc_data() -> list[LongArcData]:
    out = []
    for case in (cert.long_arc_cases()[0], cert.long_arc_cases()[-1]):
        s = cert.long_arc_search(case.vertices)
        out.append(LongArcData(case.title, to_float(case.vertices), [to_float(q.points) for q in s.squares], s.indices, s.signed_total, s.cells))
    return out


# ---------------------------------------------------------------------------
# Needle transition slide (Rounds 370--373)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class NeedleData:
    triangle: list[FloatPoint]
    transition: list[tuple[str, int, int]]
    degree_changes: list[tuple[str, str, int]]
    ordinary_loop: list[FloatPoint]


def needle_data() -> NeedleData:
    _, loop = knotted_loop(cert.ORDINARY_TRIANGLE, Fraction(1, 20))
    return NeedleData(
        triangle=to_float(cert.NEEDLE_TRIANGLE),
        transition=[(frac(d), w, k) for d, w, k in cert.needle_transition()],
        degree_changes=cert.certified_degree_changes(),
        ordinary_loop=to_float(loop),
    )


# ---------------------------------------------------------------------------
# Zero-size collapse slide: squares shrinking on a family of thinner triangles
# ---------------------------------------------------------------------------


def collapse_rows(heights=(Fraction(1), Fraction(1, 4), Fraction(1, 16), Fraction(1, 64))) -> list[tuple[str, Fraction]]:
    """Largest inscribed square on the obtuse triangle (0,0),(4,0),(1,h) as h -> 0.

    The squares survive at every stage, yet their size tends to zero: the
    collapse a limiting argument must rule out.
    """
    rows = []
    for h in heights:
        sq = enumerate_squares([P(0, 0), P(4, 0), P(1, h)]).squares
        rows.append((frac(h), max(s.side_sq for s in sq)))
    return rows


# ---------------------------------------------------------------------------
# Formalization slide
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FormalizationData:
    lean_modules: int
    lean_theorems: int
    lean_version: str
    status_counts: dict[str, int]


def formalization_data() -> FormalizationData:
    from square_peg import registry

    files = sorted((ROOT / "SquarePeg").glob("**/*.lean"))
    pat = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s", re.M)
    n_thm = sum(len(pat.findall(p.read_text(encoding="utf-8"))) for p in files)
    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":")[-1]
    counts = Counter(e["status"] for e in registry.load()["results"])
    return FormalizationData(len(files), n_thm, version, dict(counts))
