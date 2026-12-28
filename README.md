# SquarePeg

Research on the **Square Peg (Toeplitz) problem**: does every Jordan curve in the plane
contain the four vertices of a nondegenerate square? Toeplitz asked in 1911. The answer is
known for many classes of curves (convex, piecewise analytic, $C^2$, locally monotone,
finite total curvature without cusps) and open in general.

**Literature update (2026-11-29).** Asano–Ike's [rectifiable rectangular peg preprint](https://arxiv.org/abs/2412.21057) (v4, 2026-11-11) covers all rectifiable Jordan curves, hence ordinary square existence for FTC curves including cusps. Li–Pan's [finite p-variation preprint](https://arxiv.org/abs/2609.04918) extends existence to finite p-variation for p<2. Our FTC manuscript is an independent elementary, cyclic-order candidate, not a novelty claim for ordinary existence. See [literature correction and integrated cusp argument](research/2026-11-29-literature-and-cusp-integration.md).

This repository studies the step every approximation proof needs: squares found on
approximating curves may shrink to a point in the limit (**zero-size collapse**). It
combines a Lean 4 library, an exact computational package, and the research notes behind
both.

**Website:** <https://jkylearmstrong.github.io/SquarePeg/> ·
**Writeup:** [HTML](https://jkylearmstrong.github.io/SquarePeg/writeup/) and PDF on the
[release page](https://github.com/jkylearmstrong/SquarePeg/releases) ·
**Review of v0.0.1:** [`docs/review-v0.0.1.md`](docs/review-v0.0.1.md) ·
**Results registry:** [`data/results.yml`](data/results.yml)

## What is here

| Path | Contents |
| :--- | :--- |
| `SquarePeg/` | Lean 4 library (Lean v4.20.0, Mathlib v4.20.0, pinned in `lake-manifest.json`), no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound` |
| `src/square_peg/` | Python package: the Lean square detector mirrored in Python, exact inscribed squares of rational polygons, exact two-point winding for convex polygons, and the archived certificates rebuilt on the package |
| `data/results.yml` | Each result, its status (Lean, computational, conditional, open), its Lean declarations, its Python code, and its slide |
| `writeup/` | Paper-style writeup (`square_peg.qmd`), rendered to HTML on the site and to PDF on each release |
| `docs/` | Curated research documents and the v0.0.1 review |
| `research/` | Consolidated research phases 50–889, audits, and the finite-total-curvature manuscript |
| `archive/` | Original round notes and recovered verification scripts |
| `website/`, `slides/` | Quarto site (deployed to GitHub Pages) and a Manim slide deck |
| `scripts/` | Registry and site checks, `review_checks.py` (independent re-checks), `lean/ReviewChecks.lean` (axiom audit) |

## Build and check

```bash
# Lean
lake exe cache get && lake build
lake env lean scripts/lean/ReviewChecks.lean   # axiom audit of every SquarePeg declaration
lake env lean scripts/lean/ArcReturnChecks.lean # focused audit of the connected-chord supplement
lake env lean scripts/lean/PairedDepthsChecks.lean # audit of paired-depth component implications

# Python
pip install -e ".[dev,archive]"
pytest
python scripts/review_checks.py                # independent sympy/numpy re-checks
square-peg squares 0,0 4,0 2,3                 # the three inscribed squares of an acute triangle
square-peg verify                              # recompute the archived exact certificates

# Site, writeup and slides
pip install -e ".[site]" && quarto render website
quarto render writeup/square_peg.qmd
pip install -e ".[manim]" && manim -qh slides/square_peg_deck.py -a
```

CI runs all of these: `lean.yml` builds the library, runs the axiom audit and replays
every module with `lean4checker`; `python.yml` runs the tests on Python 3.10, 3.12 and
3.13; `pages.yml` builds and deploys the site; `release.yml` publishes a release with the
writeup when a `v*` tag is pushed. See `AGENTS.md` for what to keep in sync.

## Read the research

**[Living proof roadmap](docs/proof-roadmap.md)** — the active proof tree, failed branches, verified dependencies, next objective, and final conjecture goal.

[Paired-depth research and Codex handoff (December 28)](docs/paired-depths.md) explains how one outer angle lift gives paired cuts, prescribed angular shares, an alternative at identical outer marks and a stationary family covering nearby shifts. Localization and fourth contact remain open.

[Connected angular sweep and simultaneous contacts (December 27)](docs/arc-return-angular-sweep.md) records the new Lean implications, their winding inputs, and the remaining separation problem.

1. [Project overview and strategy](docs/00-project-overview.md)
2. [Square-detection equations and configuration spaces](docs/01-square-detectors.md)
3. [Local geometry, bounded turning, and compactness](docs/02-local-geometry-and-compactness.md)
4. [Cusps, spirals, and singular models](docs/03-singular-models.md)
5. [Winding, orientation, degree, and parity](docs/04-topology-and-degree.md)
6. [Computational investigations and cautions](docs/05-computational-investigations.md)
7. [Open problems and next proof steps](docs/06-open-problems.md)
8. [Research chronology and provenance](docs/07-research-log.md)
9. [Rounds 18–28: convex bounds, counterexamples, and multiscale collapse](docs/08-rounds-18-28-research-update.md)
10. [Lean formalization roadmap](docs/09-lean-formalization-roadmap.md)
11. [Square-size compactness and signed-distance proof status](docs/10-square-size-signed-distance-proof-status.md)
12. Topic notes: [signed-distance balance](docs/signed-distance-balance.md),
    [rhombus monodromy and collapse](docs/rhombus-monodromy-collapse.md),
    [quantitative collapse stability](docs/quantitative-collapse-stability.md)
13. Research phases in [`research/`](research/): from the
    [degree framework (phases 50–55)](research/phases-50-55-degree-framework.md) through
    [signed contact (phases 834–889)](research/phases-834-889-consolidated.md), the
    [noncollapse audit](research/NONCOLLAPSE_AUDIT.md), and the
    [finite-total-curvature manuscript](research/final-ftc-manuscript.md)
14. [Independent review of v0.0.1](docs/review-v0.0.1.md)

The documents in `docs/` are a curated reconstruction of research conversations from
October and November 2026, not verbatim transcripts. The exact certificates in
`archive/recovered/` are recomputed by `square-peg verify` and the test suite.

## Where things stand

Every result is labelled in [`data/results.yml`](data/results.yml) as proved in Lean,
an exact computation on examples, conditional on a named hypothesis, or open.

**Proved in Lean.** Every Jordan curve with a weakly monotone projection near
each point contains a square. The direction can vary. A [stronger local
theorem](SquarePeg/RoughTipSquare.lean) also allows two graph arms at a tip
with a separating line and a bound on repeated pairs of heights. The
[proof guide](research/c4-lean-continuation.md) explains that result.
A [further square theorem](SquarePeg/SectorSquare.lean) allows repeated
heights at two-graph tips under bounds on height divided by distance along
the graph axis. The [nested families guide](research/c4-nested-sweeps.md)
gives the thresholds, an oscillating example and the obstacle for arbitrary curves.
The [height tests](research/c4-height-peaks.md) in
[PeakSquare](SquarePeg/PeakSquare.lean) can also detect an obstruction
when both height ratios tend to zero.

[WidthSquare](SquarePeg/WidthSquare.lean) gives a separate sufficient
condition. Locally, each set of four distinct points must fit inside
some strip of width at most half its own diameter. The
[trapezoid proof](research/c4-trapezoid-width.md) explains the
slightly weaker test on diagonal projections used in Lean.

**Other Lean results.** The square detector; side length controls degeneracy; the
survival-or-collapse dichotomy for bounded square parameters; a uniform positive lower bound
on side length gives a square on the limit curve; Lipschitz-graph, strip-width and two-ray
obstructions to squares; the nonvanishing half of Hugelmeyer's two-point map; and the
algebraic and analytic lemmas of the finite-total-curvature argument (contact existence,
contraction bounds, the bounded-variation noncollapse step).

**Computed exactly.** Inscribed squares of rational polygons (three on an acute triangle, one
on an obtuse one), local index cancellation on long arcs, and a certified degree change of
the two-point map on a needle triangle.

**Conditional.** The localized defect theorem assumes Hugelmeyer's odd bad-wrapping lemma
(arXiv:2301.01340, Lemma 1), recorded in Lean as the hypothesis `HugelmeyerOddWrapping`.

**Candidate, not refereed.** A proof for curves of finite total curvature *with cusps*
([manuscript](research/final-ftc-manuscript.md)). Without cusps the statement is Theorem 32
of Cantarella, Denne and McCleary (arXiv:1402.6174); the cusp analysis is the new part and
needs outside review.

**Open questions.**

1. Zero-size collapse: is there, for every Jordan curve, a sequence of approximations whose
   squares stay above a fixed size? This is the main obstacle to the general case.
2. A coordinate-free notion of the "exceptional" points where collapse can happen (the
   current Lean predicate measures slopes against the $x$-axis only).
3. Hugelmeyer's Lemma 1 in Lean, which needs degree theory on the cylinder.
4. A referee-level check and literature comparison of the cusp argument.

**Next steps.** State the converse of the square detector in Lean and bridge the library's
two point types; state the finite-total-curvature theorem as a named Lean target; send the
cusp argument out for review; extend the exact certificate suite. The
[writeup](https://jkylearmstrong.github.io/SquarePeg/writeup/) and the
[review](docs/review-v0.0.1.md) give the details.

## Upstream and collaboration

This repository is a fork of [Ccampbellwitt/SquarePeg](https://github.com/Ccampbellwitt/SquarePeg)
and tracks its `main` branch. Please keep rigorous proofs, computational evidence,
speculative ideas and discredited approaches clearly distinguished. New results should
state exact hypotheses, add an entry to `data/results.yml`, and include reproducible
supporting material.
