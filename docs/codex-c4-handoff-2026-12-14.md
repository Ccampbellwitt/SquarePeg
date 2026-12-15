# Codex handoff — C4 (2026-12-14)

## Current checkpoint — PR #221

Start from `research/c4-essential-descent-countermodel`, [draft PR #221](https://github.com/Ccampbellwitt/SquarePeg/pull/221). The latest research checkpoint is 14fd5089a59122378528f3a59923bf8cc39714ed or a descendant. Read the final C4-G section of the living roadmap, [research sections 8–19](../research/2026-12-14-c4-essential-descent-countermodel.md), the formalization audit, and [AnchoredChargeTransfer.lean](../SquarePeg/AnchoredChargeTransfer.lean). Check the exact current CI head; new algebra is not a proof of the geometric degree transfer. The older handoff below is preserved as an alternative route, not the current active objective.

**Priority:** Under square exclusion, odd side degree and zero diagonal degree give localized signed acute-middle charges for both missing signs. In the isolated charged-point subcase with distinct nonzero one-sided first-order expansions, the paper chain forces a fixed punctured arm with nonzero side charge on both directions, zero diagonal charge, and all four sign/rotation acute-anchor straddling types at every sufficiently near anchor. Their sizes are subscale, not protected. Prove incompatibility of actual straddling geometry or force a protected nondegenerate square. Algebra alone is consistent; do not assume signs persist under nonsquare homotopies. Independently audit the paper-level chain. The nonconical isolated point, nonisolated singleton charged component and nonsingleton collapse arc remain open and require independent arguments.

Use only included/free resources. Keep C4/ROOT OPEN until the full proof is established. Do not merge before checks pass.

---

## Preserved earlier minimum-scale route

Start from the latest `research/c4-constraint-compatibility` branch, open PR #215 (https://github.com/Ccampbellwitt/SquarePeg/pull/215), checkpoint dad7815ce35c3f9edadee0bfe815ad2c871ce33a or a descendant. Main alone may lack the latest research. This supersedes the December 12 handoff, which is retained as history.

## Mission
Take over the research toward the unrestricted square peg conjecture. Focus on closing C4, not on accumulating more restatements or redundant scalar lemmas. C4 and ROOT remain OPEN. Use only included subscription resources and free existing repository tooling; never purchase credits, invoke paid APIs, or incur additional charges. Stop before exceeding included allowances.

## First steps
Read AGENTS.md, docs/proof-roadmap.md (especially the final C4-G sections), docs/c4-constraint-formalization-audit.md, data/results.yml, and actual Lean statements. Check current branch and CI. At handoff the Lean build at dad7815 was in progress; earlier fixed-type head fe40f4e passed. Run lake build and python -m pytest in the configured environment. Use the repo's lean-toolchain and existing Mathlib configuration. Fix errors without weakening statements.

Independently audit the paper-level dependency chain. Prior Lean scalar certificates are not proofs of the topological steps. If any premise fails, repair it or explicitly downgrade the dependent branch before relying on it.

Read the latest notes in this order:
- research/2026-12-13-c4-b-completion-phase.md
- research/2026-12-14-c4-collar-sweep-opposite-domain-degree.md
- research/2026-12-14-c4-opposite-boundary-phase-obstruction.md
- research/2026-12-14-c4-fixed-triple-type-ordered-collapse.md
- research/2026-12-14-c4-fixed-triple-winding-labels.md
- research/2026-12-14-c4-missing-vertex-winding-crossing.md
- research/2026-12-14-c4-odd-crossing-nested-square-transport.md
- research/2026-12-14-c4-short-leg-global-incidence.md
- research/2026-12-14-c4-minimal-essential-triple-scale.md
- research/2026-12-14-c4-connected-leg-incidence-sweep.md

## Exact current objective
On the same hypothetical square-free Jordan curve Γ, actual square triples A,B,H are genuine boundary points, AB is a diagonal, H is a perpendicular completion, Q=A+B−H is missing. The paper-level chain constructs an essential compact connected triple family whose relative phase F=α(H)/α(A) has no real lift vanishing on collapse. A minimum-scale such continuum K_* has maximum diagonal M_*>0, at least 2√2 times the inradius.

The smaller genuine diagonal AH has perpendicular completions O=(A+B)/2 and T=A+H−O. The locus E where either O or T is genuine cannot carry essentiality at the minimum, because the smaller exact triple leg phases lift. Connected incidence gives a connected family covering any compact connected interior region P, with positive lower length bound 2√2 dist(P,Γ). For fixed handedness κ, genuine incidence at p has coordinates
    A=p−xe, H=p+ye, B=p+ye+κ i(x+y)e, Q=p−xe+κ i(x+y)e,
    x,y≥dist(p,Γ), x+y≤M_*/√2.
The interpolated phase sweep covers prescribed interior targets and approaches collapse at the ends. Minimality requires a fixed positive maximum gap g=min(dist(O,Γ),dist(T,Γ)) on every connected sweep crossing, independently of the chosen compact interior region.

**Missing implication:** construct an essential sweep inside E or with arbitrarily small maximum g, or force an incompatible direction-sector separation of the actual admissible incidence relation along an interior path. Neither has been proved. Aim at this geometric implication, or find an explicit counterexample to an inherited lemma. Use actual nested-cap and winding arguments from the roadmap, auditing their hypotheses. A genuine smaller essential exact triple continuum contradicts minimality by the factor 1/√2. Shorter chords alone do not suffice.

## Guardrails
Preserve earlier branches. Global minimizers need not have the all-zero winding label. The all-zero branch forces odd intersection degree for an extra genuine contact X on open HQ, not necessarily the center. The convex hexagon countermodel rules out automatic nested completion. Ordinary mod-two cycles lose double winding; local folds and unbounded multiplicity are not excluded. A continuum need not be path connected; surjectivity is not continuous selection; separate covering families need not share witnesses. Angular phase 1 need not mean collapse. Do not assume comparable shrinking scales, local flatness, or finite multiplicity.

## Deliverables
Produce an actual proof attempt, exact hypotheses, full argument or precise obstruction/countermodel, and dependency/status changes. Formalize substantive mathematics in Lean where possible; no sorry, admit, axiom, native_decide, weakened target or hidden new hypotheses. Distinguish paper-level topology, conditional arguments and machine-checked theorems. Update the existing roadmap, audit and registry when appropriate; follow AGENTS.md. Use scoped commits and a PR from the latest research head; avoid overwriting or force-pushing. Merge only after relevant checks pass and status labels are accurate. Report actual test results. If no valid advance exists, document the precise unresolved step rather than pretending progress. Success means a rigorous nondegenerate square on every continuous Jordan curve without unproved essential premises. Until then C4/ROOT OPEN.
