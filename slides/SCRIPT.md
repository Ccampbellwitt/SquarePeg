# Presentation order, render settings, and speaker script

Every number on the slides is computed when the deck renders, from `square_peg`
through `slides/deck_content.py`. `tests/test_slides.py` checks those numbers
against the archived certificates and the Lean sources, and checks that this
script lists every scene in `SCENE_ORDER` in the same order.

## Rendering

```bash
pip install -e ".[manim]"
manim -pql slides/square_peg_deck.py TitleOverviewScene   # fast preview of one scene
manim -qh slides/square_peg_deck.py -a                    # whole deck, 1080p60
```

The scenes use `Text`/`MarkupText` only, so no LaTeX installation is needed.

## Scene order

1. `TitleOverviewScene`: the problem, and the Lean, Python and archive pillars
2. `DetectorScene`: square detector and side length (`Geometry.lean`, `SideLength.lean`)
3. `TriangleSquaresScene`: exact inscribed squares (acute triangle 3, obtuse triangle 1)
4. `LongArcCancellationScene`: long-arc index cancellation certificate
5. `NeedleTransitionScene`: two-point winding 2, 1, 0 on the needle triangle (Rounds 370–373)
6. `ZeroSizeCollapseScene`: survival-or-collapse (`SurvivalDichotomy.lean`) and the open obstacle
7. `FormalizationScene`: what is checked in Lean 4 and in Python

## Speaker script

### 1. `TitleOverviewScene`

> In 1911 Otto Toeplitz asked whether every closed curve that does not cross itself contains the four corners of a square. It is true for convex curves, smooth curves and many other classes, and still open in general. This project has three parts: a Lean 4 library of rigorous lemmas, a Python package that computes squares and winding numbers exactly, and an archive of research rounds that records what worked and what failed. We do not claim a proof.

### 2. `DetectorScene`

> A square is described by a base corner (a, b) and a side vector (u, v). Its four corners satisfy four linear equations: the diagonals share a midpoint, and one diagonal is the other turned a quarter. These identities are proved in `Geometry.lean`, and `SideLength.lean` shows every side has squared length u² + v². Because the equations are linear, putting one corner on each of four polygon edges gives a 4×4 linear system.

### 3. `TriangleSquaresScene`

> Solving that system on every choice of four edges finds every inscribed square of a rational polygon exactly. An acute triangle has three squares, one standing on each side. An obtuse triangle has only one, on its longest side. The side lengths shown are exact fractions.

### 4. `LongArcCancellationScene`

> Each transverse square carries an index, the sign of the system's determinant. Take a long vertical line with a polygonal detour. The detour creates squares, but they come in pairs with indices plus one and minus one, so the total is zero. The archived certificate checks this for several detours, and the package reproduces it number for number.

### 5. `NeedleTransitionScene`

> The two-point map takes a chord of the curve, completes it to a square, and records how far the two new corners are from the curve. A square is a zero of this map. For a convex polygon the map is piecewise affine, so its winding number can be computed exactly. On a very thin needle triangle the winding drops from 2 to 1 to 0 as the chord shrinks, which certifies a degree change of minus one on each strip between those scales.

### 6. `ZeroSizeCollapseScene`

> Lean proves the limiting step: bounded squares have a limit that either survives or collapses to a single point, and a uniform lower bound on size forces survival. The obstacle is that bound. On these flattening triangles the largest square shrinks to nothing, which is expected because the curves themselves flatten. For approximations of a genuine Jordan curve no such lower bound is known. Ruling out this zero-size collapse is the open step.

### 7. `FormalizationScene`

> The Lean library is sorry-free and axiom-free, checked on every pull request. The Python package checks exact examples and reproduces the recovered certificates. The registry in `data/results.yml` tags each result as proved, computed, conditional or open, so the rigorous parts stay separate from the evidence.
