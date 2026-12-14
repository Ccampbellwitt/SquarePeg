# Repository guidelines

## Keep these in sync

When you add, rename or move a Lean theorem that a tracked result depends on, or change
the Python package, update:

1. `data/results.yml` (Lean file and symbol, Python reference, status, slide)
2. `slides/deck_content.py` and `slides/square_peg_deck.py` if a slide shows the result,
   and `slides/SCRIPT.md` (scene list and speaker notes, in `SCENE_ORDER` order)
3. `website/*.qmd` if a page describes it
4. `README.md` if the layout or commands change

`pytest` enforces most of this: `tests/test_registry.py` fails if a Lean declaration,
Python object or file named in `data/results.yml` is missing; `tests/test_slides.py`
checks the slide numbers and the scene order in `SCRIPT.md`; `tests/test_lean_sources.py`
fails on `sorry`, `admit`, `native_decide` or `axiom` in `SquarePeg/`.

## Status labels

Keep rigorous proofs, computations, conditional arguments and open problems separate.
Use the `status` values in `data/results.yml` (`lean`, `computational`, `numerical`,
`conditional`, `open`) and never describe a computation on examples as a proof.

## Archive

`archive/` holds recovered research files and stays as recovered. Run its scripts through
`square_peg.archive.run_script`, which redirects their outputs to a working folder.

## Website

The Quarto project is `website/`, rendering to `_site/` (not committed). The pre-render
hook `website/_sync_sources.py` copies `docs/*.md` into the site and builds
`website/explorer.qmd` from `explorer.template.qmd` by embedding the current
`square_peg` modules, so edit the template, not the generated file.

## Living proof roadmap

Before continuing mathematical research, consult `docs/proof-roadmap.md`, the
result registry and linked existing proofs. Update the same roadmap in every
substantive research PR: record the current objective, dependency/status changes,
failed shortcuts and source links. Preserve the final unrestricted theorem as an
unreached goal until a full proof is established. Distinguish Lean certificates
from paper-level results; do not treat conditional extraction as proved.

## Current Codex research handoff

For C4 on this branch, start with `docs/codex-c4-handoff-2026-12-14.md` and the linked roadmap and audit. Pursue the stated missing geometric implication, preserve earlier research, and keep C4/ROOT open until the full proof is established. Use only included/free resources; do not purchase credits or incur additional charges.
