"""Manim presentation for the SquarePeg project.

Every number and shape on a slide is computed live from ``square_peg`` through
``slides/deck_content.py`` (checked by ``tests/test_slides.py``). The scenes use
``Text``/``MarkupText`` only, so they render without a LaTeX installation.

Render one scene after installing the optional Manim extra:
    pip install -e ".[manim]"
    manim -pql slides/square_peg_deck.py TitleOverviewScene

Render the whole deck in order:
    manim -qh slides/square_peg_deck.py -a

Scenes, in presentation order (``SCENE_ORDER``):
    TitleOverviewScene         The problem and the project's three pillars
    DetectorScene              Square detector and side length (Geometry.lean, SideLength.lean)
    TriangleSquaresScene       Exact squares: acute triangle 3, obtuse triangle 1
    LongArcCancellationScene   Long-arc index cancellation certificate
    NeedleTransitionScene      Two-point winding 2 -> 1 -> 0 on a needle triangle
    ZeroSizeCollapseScene      Survival-or-collapse and the open obstacle
    FormalizationScene         What is checked in Lean 4 and Python
"""

from __future__ import annotations

import sys
from pathlib import Path

from manim import (
    BLUE,
    DOWN,
    GREEN,
    GREY_B,
    LEFT,
    ORANGE,
    RED,
    RIGHT,
    UP,
    WHITE,
    YELLOW,
    Create,
    Dot,
    FadeIn,
    MarkupText,
    Polygon,
    Scene,
    Text,
    VGroup,
    VMobject,
    Write,
)

sys.path.insert(0, str(Path(__file__).resolve().parent))

import deck_content as dc  # noqa: E402


def header(text: str, color=BLUE) -> Text:
    return Text(text, font_size=34, color=color).to_edge(UP, buff=0.4)


def fit(points, width: float, height: float, center=(0.0, 0.0)):
    """Affinely map float points into a box of the given size around ``center``."""
    xs = [p[0] for p in points]
    ys = [p[1] for p in points]
    sx = (max(xs) - min(xs)) or 1.0
    sy = (max(ys) - min(ys)) or 1.0
    k = min(width / sx, height / sy)
    cx = (max(xs) + min(xs)) / 2
    cy = (max(ys) + min(ys)) / 2

    def m(p):
        return (center[0] + k * (p[0] - cx), center[1] + k * (p[1] - cy), 0.0)

    return m


def poly_mobject(points, mapper, color=WHITE, closed=True, width=4) -> VMobject:
    pts = [mapper(p) for p in points]
    if closed:
        return Polygon(*pts, color=color, stroke_width=width)
    path = VMobject(color=color, stroke_width=width)
    path.set_points_as_corners(pts)
    return path


class TitleOverviewScene(Scene):
    """Opening slide: the Toeplitz problem and how the project attacks it."""

    def construct(self) -> None:
        f = dc.formalization_data()
        title = Text("The Square Peg Problem", font_size=46, color=BLUE).to_edge(UP, buff=0.7)
        q = Text("Does every Jordan curve contain the four corners of a square?", font_size=24, color=GREY_B).next_to(title, DOWN, buff=0.3)
        pillars = VGroup(
            Text(f"Lean 4 ({f.lean_version}) + Mathlib: {f.lean_modules} modules, {f.lean_theorems} theorems", font_size=22, color=YELLOW),
            Text("Python: exact rational squares and two-point winding", font_size=22, color=GREEN),
            Text("Research archive: rounds, certificates, counterexamples", font_size=22, color=ORANGE),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.3).next_to(q, DOWN, buff=0.8)
        footer = Text("Open since 1911. This project does not claim a proof.", font_size=20, color=RED).to_edge(DOWN, buff=0.5)
        self.play(Write(title), FadeIn(q, shift=UP * 0.2))
        self.play(FadeIn(pillars, lag_ratio=0.2))
        self.play(FadeIn(footer))
        self.wait(2)


class DetectorScene(Scene):
    """Geometry.lean / SideLength.lean: the four linear detector equations."""

    def construct(self) -> None:
        d = dc.detector_data()
        title = header("The square detector", YELLOW)
        m = fit(d.corners, 3.2, 3.2, (-3.6, -0.3))
        square = poly_mobject(d.corners, m, color=YELLOW)
        labels = VGroup(*[Text(f"p{i}", font_size=22).next_to(Dot(m(p)), dir_, buff=0.15) for i, (p, dir_) in enumerate(zip(d.corners, (DOWN, RIGHT, UP, LEFT)))])
        eqs = VGroup(
            Text("Ax = p0.x + p2.x - p1.x - p3.x = 0", font_size=22),
            Text("Ay = p0.y + p2.y - p1.y - p3.y = 0", font_size=22),
            Text("Bx = p2.x - p0.x - (p3.y - p1.y) = 0", font_size=22),
            Text("By = p2.y - p0.y + (p3.x - p1.x) = 0", font_size=22),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.25).shift(RIGHT * 2.6 + UP * 0.6)
        a, b, u, v = (dc.frac(x) for x in d.params)
        example = Text(f"(a,b,u,v) = ({a},{b},{u},{v}):  detector = {tuple(int(x) for x in d.detector)},  sideSq = {dc.frac(d.side_sq)}",
                       font_size=20, color=GREEN).to_edge(DOWN, buff=1.2)
        note = Text("Linear in the corners, so on four polygon edges it is a 4x4 linear system.", font_size=20, color=GREY_B).to_edge(DOWN, buff=0.5)
        self.play(Write(title))
        self.play(Create(square), FadeIn(labels))
        self.play(FadeIn(eqs, lag_ratio=0.2))
        self.play(FadeIn(example))
        self.play(FadeIn(note))
        self.wait(2)


class TriangleSquaresScene(Scene):
    """Exact inscribed squares: an acute triangle has 3, an obtuse triangle 1."""

    def construct(self) -> None:
        title = header("Exact inscribed squares", GREEN)
        groups = VGroup()
        colors = (YELLOW, GREEN, ORANGE)
        for t, cx in zip(dc.triangle_data(), (-3.4, 3.4)):
            m = fit(t.polygon, 5.0, 3.4, (cx, 0.3))
            g = VGroup(poly_mobject(t.polygon, m))
            for sq, col in zip(t.squares, colors):
                g.add(poly_mobject(sq, m, color=col, width=3))
            cap = Text(f"{t.name}: {len(t.squares)} square{'s' if len(t.squares) != 1 else ''}", font_size=24).next_to(g, DOWN, buff=0.4)
            sides = Text("side^2 = " + ", ".join(dc.frac(s) for s in t.side_sqs), font_size=18, color=GREY_B).next_to(cap, DOWN, buff=0.2)
            groups.add(VGroup(g, cap, sides))
        note = Text("Every cell of four edges solved over Q: no floating point, nothing missed.", font_size=20, color=GREY_B).to_edge(DOWN, buff=0.4)
        self.play(Write(title))
        for g in groups:
            self.play(Create(g[0]), FadeIn(g[1]), FadeIn(g[2]))
        self.play(FadeIn(note))
        self.wait(2)


class LongArcCancellationScene(Scene):
    """Long-arc certificate: indices of squares on straight-ended detours cancel."""

    def construct(self) -> None:
        title = header("Long-arc cancellation", ORANGE)
        rows = dc.long_arc_data()
        groups = VGroup()
        for r, cx in zip(rows, (-3.4, 3.4)):
            m = fit(r.arc[1:-1] + [(r.arc[1][0], 2500.0), (r.arc[-2][0], -2500.0)], 4.6, 3.6, (cx, 0.2))
            arc = [(r.arc[1][0], 2500.0)] + r.arc[1:-1] + [(r.arc[-2][0], -2500.0)]
            g = VGroup(poly_mobject(arc, m, closed=False))
            for sq, idx in zip(r.squares, r.indices):
                g.add(poly_mobject(sq, m, color=GREEN if idx > 0 else RED, width=3))
            cap = Text(f"indices {r.indices}  sum = {r.signed_total}", font_size=22).next_to(g, DOWN, buff=0.35)
            groups.add(VGroup(g, cap))
        note = Text(f"{rows[0].cells} edge cells per arc, solved exactly; green = +1, red = -1.", font_size=20, color=GREY_B).to_edge(DOWN, buff=0.4)
        self.play(Write(title))
        for g in groups:
            self.play(Create(g[0]), FadeIn(g[1]))
        self.play(FadeIn(note))
        self.wait(2)


class NeedleTransitionScene(Scene):
    """Rounds 370-373: exact two-point winding drops 2 -> 1 -> 0 on a needle triangle."""

    def construct(self) -> None:
        d = dc.needle_data()
        title = header("Two-point winding on a needle", YELLOW)
        defs = MarkupText("G(t, δ) = ( f(c), f(d) ),   c, d = completed corners on the chord γ(t), γ(t+δ)", font_size=20).next_to(title, DOWN, buff=0.3)
        m = fit(d.ordinary_loop, 3.0, 3.0, (-4.0, -0.6))
        loop = poly_mobject(d.ordinary_loop, m, color=GREEN, closed=False, width=3)
        origin = Dot(m((0.0, 0.0)), color=RED)
        loop_cap = Text("G loop, ordinary triangle, δ = 1/20", font_size=18, color=GREY_B).next_to(loop, DOWN, buff=0.3)
        table = VGroup(
            Text("δ          winding    exact knots", font_size=22, color=BLUE),
            *[Text(f"{delta:<10} {w:^9}  {k:^10}", font_size=22) for delta, w, k in d.transition],
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.25).shift(RIGHT * 2.4 + UP * 0.1)
        deg = Text("\n".join(f"degree on {lo} < δ < {hi}:  {k}" for lo, hi, k in d.degree_changes), font_size=20, color=YELLOW).next_to(table, DOWN, buff=0.45)
        note = Text("Needle (0,0), (2,0), (1999/1000, 1/1000). Rational arithmetic, no sampling.", font_size=19, color=GREY_B).to_edge(DOWN, buff=0.4)
        self.play(Write(title), FadeIn(defs))
        self.play(Create(loop), FadeIn(origin), FadeIn(loop_cap))
        self.play(FadeIn(table, lag_ratio=0.2))
        self.play(FadeIn(deg), FadeIn(note))
        self.wait(2)


class ZeroSizeCollapseScene(Scene):
    """SurvivalDichotomy.lean and the open obstacle: squares may shrink to a point."""

    def construct(self) -> None:
        title = header("The obstacle: zero-size collapse", RED)
        lean = VGroup(
            Text("Proved in Lean:", font_size=24, color=BLUE),
            Text("bounded squares have a limit that survives or collapses to a point", font_size=20),
            Text("a uniform bound side² ≥ δ > 0 gives a genuine square in the limit", font_size=20),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.2).next_to(title, DOWN, buff=0.5).to_edge(LEFT, buff=0.8)
        rows = dc.collapse_rows()
        table = VGroup(
            Text("triangle (0,0),(4,0),(1,h):  largest side²", font_size=20, color=YELLOW),
            *[Text(f"h = {h:<6}  {dc.frac(s)}", font_size=20) for h, s in rows],
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.18).next_to(lean, DOWN, buff=0.5).align_to(lean, LEFT)
        note = Text(
            "Here the curves flatten, so collapse is expected. For approximations of a\n"
            "genuine Jordan curve, no lower bound on square size is known: that is the open step.",
            font_size=19, color=GREY_B, line_spacing=1.1,
        ).to_edge(DOWN, buff=0.4)
        self.play(Write(title))
        self.play(FadeIn(lean, lag_ratio=0.2))
        self.play(FadeIn(table, lag_ratio=0.2))
        self.play(FadeIn(note))
        self.wait(2)


class FormalizationScene(Scene):
    """Closing slide: where each result is checked."""

    def construct(self) -> None:
        f = dc.formalization_data()
        c = f.status_counts
        title = header("How the results are checked", GREEN)
        lean = VGroup(
            Text(f"Lean 4 {f.lean_version} + Mathlib", font_size=26, color=BLUE),
            Text(f"{f.lean_modules} modules, {f.lean_theorems} theorems, no sorry / axiom", font_size=20),
            Text(f"{c.get('lean', 0)} registry results proved in Lean", font_size=20, color=GREY_B),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.2)
        python = VGroup(
            Text("Python (square_peg)", font_size=26, color=ORANGE),
            Text("exact inscribed squares, two-point winding, archived certificates", font_size=20),
            Text(f"{c.get('computational', 0)} exact computations, {c.get('conditional', 0)} conditional, {c.get('open', 0)} open", font_size=20, color=GREY_B),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.2)
        cols = VGroup(lean, python).arrange(DOWN, buff=0.6, aligned_edge=LEFT).next_to(title, DOWN, buff=0.6)
        footer = Text("github.com/jkylearmstrong/SquarePeg", font_size=20, color=GREY_B).to_edge(DOWN, buff=0.5)
        self.play(Write(title))
        self.play(FadeIn(lean, shift=RIGHT * 0.2), FadeIn(python, shift=LEFT * 0.2))
        self.play(FadeIn(footer))
        self.wait(2)


#: Presentation order; ``tests/test_slides.py`` checks every Scene is listed here and in SCRIPT.md.
SCENE_ORDER: tuple[type[Scene], ...] = (
    TitleOverviewScene,
    DetectorScene,
    TriangleSquaresScene,
    LongArcCancellationScene,
    NeedleTransitionScene,
    ZeroSizeCollapseScene,
    FormalizationScene,
)
