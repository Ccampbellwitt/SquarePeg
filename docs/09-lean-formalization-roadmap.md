# Lean 4 formalization: phases 1–3

**Status:** The library compiles in CI (`.github/workflows/lean.yml`: `lake build`, an axiom audit of every `SquarePeg.*` declaration, and a `lean4checker` replay of every module); see `docs/review-v0.0.1.md`. No completed proof of the general Square Peg conjecture.

## Phase 1: foundation
- `SquarePeg/Geometry.lean`: coordinate parametrization of oriented squares and four algebraic detector-zero identities. Each theorem contains an explicit proof script and no `sorry`.
- `SquarePeg/Flatness.lean`: arithmetic width contradiction given geometric hypotheses, and a simple strip-width inequality given its hypotheses. These do **not** yet establish the geometric hypotheses.
- CI workflow runs Lean through the repository's pinned toolchain and Mathlib dependency.

## Phase 2: geometric theorems to formalize
1. Prove the square's horizontal and vertical spans are equal, including degenerate orientation cases.
2. Define Lipschitz graphs as subsets of ℝ² and derive the width hypotheses from membership.
3. Prove the square minimum strip width equals its side length. Then derive the beta-number lower bound.
   - Done for the width part in `SquarePeg/WidthBounds.lean`: `square_width_ge` (width ≥ side in every direction), `side_lt_of_square_in_strip`, and the right-isosceles bounds `right_isosceles_width_ge` (side ≤ √2 · width) and `right_isosceles_far_from_level`. The beta-number corollary is still to do.
4. Prove the two-ray exclusion with explicit case splitting and handle escape-to-infinity in normalized sequences.
   - Two-ray exclusion done in `SquarePeg/TwoRays.lean` (`not_square_on_two_rays`, `not_three_vertices_on_line`). Escape to infinity is still to do.
5. Audit the Round 23 centered-square argument: first verify the polar-area calculation, then the uniform noncollapsing and collapsing cases.

## Named literature hypotheses
- `SquarePeg/HugelmeyerHypothesis.lean` records Hugelmeyer's odd bad-wrapping lemma (arXiv:2301.01340, Lemma 1) as the `Prop` `HugelmeyerOddWrapping`, in fixed-gap form. It is a hypothesis, not an axiom. The nonvanishing half (`hugelmeyerLoop_ne_zero`) is proved.

## Phase 3: unresolved global proof
- Define ordered cyclic four-point configuration space for Jordan embeddings.
- Investigate an equivariant/relative square detector and the total-collision boundary.
- Propose a scale-truncated degree or mod-2 count only after proving its invariance and boundary accounting.
- A declaration of the unrestricted Square Peg conjecture must **not** be accompanied by `sorry`, `admit`, or an unproved axiom and then presented as a theorem.

## Verification criteria
- `lake update` (or resolve pinned dependencies), `lake exe cache get`, and `lake build` complete successfully.
- Check for `sorry` and `axiom` in source.
- CI status must be inspected; the presence of proof scripts alone does not establish they compile.

The research archive is at `docs/08-rounds-18-28-research-update.md`.
