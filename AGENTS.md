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

For the paired-depth route, start with [the December 27 Codex handoff](docs/codex-c4-handoff-2026-12-27-paired-depths.md) and use the current ten-role team. Its geometric bridge remains a paper-level task and the general C4 goal remains open.

For the original C4 route, start with `docs/codex-c4-handoff-2026-12-14.md` and the linked roadmap and audit. Pursue the stated missing geometric implication, preserve earlier research, and keep C4/ROOT open until the full proof is established. Use only included/free resources; do not purchase credits or incur additional charges.

## Ten-role Square Peg research team

For team proof sessions the Lead coordinates nine researchers. Aim for the
following split of research effort across a session. Adjust as needed and
record material deviations. These percentages are planning targets.

- **60% current proof.** Lead integrates and checks Lean dependencies.
  Degree handles winding, Connector handles separation, Turn handles angular
  constraints, Cusp handles singular behavior and Scale handles degeneration.
  [Euclid](.codex/agents/euclid.toml) attempts an unresolved implication independently.
- **20% alternative approaches.** [Gauss](.codex/agents/gauss.toml) explores
  configuration spaces and topological obstructions. [Ramanujan](.codex/agents/ramanujan.toml)
  develops a separate route. Give both the problem and constraints before
  sharing proposed solutions to reduce anchoring.
- **20% adversarial review.** [Erdős](.codex/agents/erdos.toml) seeks
  counterexamples to proposed lemmas. Pair each key claim with a second
  reviewer who did not develop it. Rotate this duty across the team.

Use the linked profiles by their file stems. If custom roles are unavailable,
pass the profile instructions to general research subagents. With limited
concurrency, run assignments in batches and reserve a final review pass.
The lead keeps a written record of assignments and results.

- The coordinator shares the current objective, definitions, branch or commit,
  and the assignments. Give Euclid one unresolved implication or a
  deliberate independent proof attempt. Avoid duplicating other work by default.
- Euclid sends the team a precise lemma, its dependencies, a proof or the first
  unproved step, and a test that could falsify it. Flag assumptions that differ
  from those used by the other researchers.
- A different team member checks the argument independently. Euclid responds
  to objections before the coordinator integrates the result. Record unresolved
  disagreements as open and preserve counterexamples and failed attempts.
- Use the shared roadmap and linked research notes for continuity. The
  coordinator merges overlapping edits and records the review outcome and
  next assignment. Identify any team member or review that did not run.
