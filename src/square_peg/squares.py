"""Exact enumeration of squares inscribed in rational polygons and polygonal arcs.

For four edges ``e0 <= e1 <= e2 <= e3`` (in boundary order) put one corner on each,
``p_j = start(e_j) + u_j * direction(e_j)``. The square detector is linear in the
corners, so the four conditions are a 4x4 rational linear system in ``u``. Solving
every such *cell* exactly finds every inscribed square whose corners appear in
counterclockwise order along the boundary, with no floating point anywhere.

The sign of the system's determinant is the local index of a transverse square;
the recovered long-arc certificate (``archive/recovered/square_peg_long_arc_certificate.py``)
checks that these indices cancel on straight-ended detours.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations_with_replacement
from typing import Callable, Sequence

from .detector import detector as lean_detector
from .detector import square_parameters, side_sq
from .geometry import Point, ensure_ccw, orient, sub

Detector = Callable[[Sequence[Point]], tuple]


@dataclass(frozen=True)
class InscribedSquare:
    """One inscribed square found by :func:`enumerate_squares`."""

    points: tuple[Point, Point, Point, Point]
    edges: tuple[int, int, int, int]
    params: tuple[Fraction, Fraction, Fraction, Fraction]
    det: Fraction

    @property
    def transverse(self) -> bool:
        """All four corners are interior to their edges and the cell is nonsingular."""
        return self.det != 0 and all(0 < u < 1 for u in self.params)

    @property
    def index(self) -> int | None:
        """Local index ``sign(det)`` of a transverse square, else ``None``."""
        if not self.transverse:
            return None
        return 1 if self.det > 0 else -1

    @property
    def side_sq(self) -> Fraction:
        _, _, u, v = square_parameters(self.points)
        return side_sq(u, v)


@dataclass
class SquareSearch:
    """Result of an exact search: squares plus bookkeeping about the cells."""

    squares: list[InscribedSquare]
    cells: int
    singular_cells: list[tuple[int, ...]] = field(default_factory=list)
    collinear_singular_cells: int = 0

    @property
    def degenerate_cells(self) -> int:
        """Singular cells that are not collinear: a sliding family of squares may live there.

        Example: two parallel edges carrying two corners each. Only the family's
        end positions (where a corner reaches a polygon vertex) are reported.
        """
        return len(self.singular_cells) - self.collinear_singular_cells

    @property
    def indices(self) -> tuple[int | None, ...]:
        return tuple(s.index for s in self.squares)

    @property
    def signed_total(self) -> int:
        return sum(i for i in self.indices if i is not None)


def _solve4(a: list[list[Fraction]], rhs: list[Fraction]) -> tuple[list[Fraction] | None, Fraction]:
    """Gaussian elimination over Q; returns ``(solution, determinant)``."""
    m = [row[:] + [r] for row, r in zip(a, rhs)]
    det = Fraction(1)
    for j in range(4):
        piv = next((k for k in range(j, 4) if m[k][j] != 0), None)
        if piv is None:
            return None, Fraction(0)
        if piv != j:
            m[j], m[piv] = m[piv], m[j]
            det = -det
        p = m[j][j]
        det *= p
        for k in range(j, 5):
            m[j][k] /= p
        for i in range(4):
            if i != j and m[i][j] != 0:
                f = m[i][j]
                for k in range(j, 5):
                    m[i][k] -= f * m[j][k]
    return [m[i][4] for i in range(4)], det


def _edges(verts: Sequence[Point], closed: bool) -> list[tuple[Point, Point]]:
    n = len(verts)
    k = n if closed else n - 1
    return [(verts[i], verts[(i + 1) % n]) for i in range(k)]


def enumerate_squares(
    verts: Sequence[Point],
    *,
    closed: bool = True,
    detector: Detector = lean_detector,
    orient_ccw: bool = True,
) -> SquareSearch:
    """Find every inscribed square of a rational polygon (``closed=True``) or arc.

    A closed polygon is first oriented counterclockwise (``orient_ccw``), so that
    every inscribed square is met in its counterclockwise vertex order. Squares
    with a corner at a polygon vertex are reported once, with ``index = None``.
    """
    verts = [(Fraction(x), Fraction(y)) for x, y in verts]
    if closed and orient_ccw:
        verts = ensure_ccw(verts)
    edges = _edges(verts, closed)
    zero = (Fraction(0), Fraction(0))
    found: dict[frozenset, InscribedSquare] = {}
    cells = 0
    singular: list[tuple[int, ...]] = []
    collinear = 0
    for e in combinations_with_replacement(range(len(edges)), 4):
        cells += 1
        base = [edges[k][0] for k in e]
        dirs = [sub(edges[k][1], edges[k][0]) for k in e]
        b = detector(base)
        cols = [detector([dirs[k] if j == k else zero for j in range(4)]) for k in range(4)]
        a = [[Fraction(cols[j][i]) for j in range(4)] for i in range(4)]
        u, det = _solve4(a, [-Fraction(x) for x in b])
        if u is None:
            singular.append(e)
            pts = base + [edges[k][1] for k in e]
            o = pts[0]
            w = next((sub(p, o) for p in pts if p != o), None)
            if w is None or all(orient(o, (o[0] + w[0], o[1] + w[1]), p) == 0 for p in pts):
                collinear += 1
            continue
        if any(x < 0 or x > 1 for x in u):
            continue
        if any(e[j] == e[j + 1] and u[j] >= u[j + 1] for j in range(3)):
            continue
        pts = tuple((base[j][0] + u[j] * dirs[j][0], base[j][1] + u[j] * dirs[j][1]) for j in range(4))
        if len(set(pts)) != 4:
            continue
        key = frozenset(pts)
        sq = InscribedSquare(points=pts, edges=tuple(e), params=tuple(u), det=det)
        prev = found.get(key)
        if prev is None or (sq.transverse and not prev.transverse):
            found[key] = sq
    return SquareSearch(
        squares=list(found.values()),
        cells=cells,
        singular_cells=singular,
        collinear_singular_cells=collinear,
    )


def inscribed_squares(poly: Sequence[Point]) -> list[InscribedSquare]:
    """Inscribed squares of a closed rational polygon (convenience wrapper)."""
    return enumerate_squares(poly, closed=True).squares


def largest_square(poly: Sequence[Point]) -> InscribedSquare | None:
    squares = inscribed_squares(poly)
    return max(squares, key=lambda s: s.side_sq, default=None)
