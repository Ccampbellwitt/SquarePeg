# SquarePeg

Research archive on the **Square Peg (Toeplitz) conjecture**: does every planar Jordan curve contain four distinct points forming a nondegenerate square?

> **Research status:** Work in progress. This repository does **not** contain a complete proof for arbitrary Jordan curves. It records rigorous local observations, conditional arguments, computational investigations, counterexamples to proposed approaches, and open proof obligations.

## Read the research

1. [Project overview and strategy](docs/00-project-overview.md)
2. [Square-detection equations and configuration spaces](docs/01-square-detectors.md)
3. [Local geometry, bounded turning, and compactness](docs/02-local-geometry-and-compactness.md)
4. [Cusps, spirals, and singular models](docs/03-singular-models.md)
5. [Winding, orientation, degree, and parity](docs/04-topology-and-degree.md)
6. [Computational investigations and cautions](docs/05-computational-investigations.md)
7. [Open problems and next proof steps](docs/06-open-problems.md)
8. [Research chronology and provenance](docs/07-research-log.md)
9. [Rounds 18–28: convex bounds, counterexamples, and multiscale collapse](docs/08-rounds-18-28-research-update.md)

## Central challenge

Smooth approximations of a Jordan curve may each contain squares while their square side lengths shrink to zero. The project aims to understand this **total-collision boundary** and find a global invariant or geometric argument forcing at least one square at positive scale.

## Archival note

These documents are a **curated reconstruction** of earlier Square Peg research conversations, primarily from October 2026, rather than a verbatim chat export or a complete copy of previously generated files. Reported computational certificates have not been independently rerun here. Statements requiring exact model hypotheses are labeled accordingly.

## Python package, website, and slides

Alongside the Lean library (`SquarePeg/`), this repository has an exact computational
companion and a research portal:

| Path | Contents |
| :--- | :--- |
| `src/square_peg/` | Python package: the Lean square detector mirrored in Python (`detector.py`), exact inscribed squares of rational polygons (`squares.py`), exact two-point winding for convex polygons (`winding.py`), the recovered certificates rebuilt on the package (`certificates.py`), and a runner for the scripts in `archive/recovered/` (`archive.py`) |
| `data/results.yml` | Traceability registry: each result, its status (Lean, computational, conditional, open), its Lean declarations, its Python code, and its slide |
| `website/` | Quarto site (Home, Research, Lean Proofs, Results, Verifiers, in-browser Shinylive Explorer, Slides), deployed to GitHub Pages by `.github/workflows/pages.yml` |
| `slides/` | Manim deck (`square_peg_deck.py`) whose numbers come from `deck_content.py`, plus the speaker script `SCRIPT.md` |
| `tests/` | `pytest` suite: package, certificates, archive scripts, registry links, Lean `sorry`/`axiom` scan, slides, and site checks |

```bash
pip install -e ".[dev,archive]"
pytest -v
square-peg squares 0,0 4,0 2,3      # the three inscribed squares of an acute triangle
square-peg verify                   # recompute the archived exact certificates
```

Build the site locally with `pip install -e ".[site]"` and `quarto render website`
(output in `_site/`). Render the slides with `pip install -e ".[manim]"` and
`manim -qh slides/square_peg_deck.py -a`. See `AGENTS.md` for what to keep in sync.

## Collaboration

Please keep rigorous proofs, computational evidence, speculative ideas, and discredited approaches clearly distinguished. New results should include exact hypotheses, derivations, and reproducible supporting material.
