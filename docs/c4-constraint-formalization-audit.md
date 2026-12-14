# C4 constraint formalization audit
2026-12-13. Goal: formalize the constraint chain, with no sorry, admit, or added axioms. Preserve C4-A and K01–K96. ROOT/C4 OPEN. This is a backlog and scope audit, not a certification that every listed theorem has compiled. Existing main branch supporting lemmas remain in the default build. New module SquarePeg/ConstraintSpace.lean is imported in SquarePeg.lean; check the exact PR head Lean workflow before assigning verified status.

| Ledger / framework | Formalization scope | Remaining obligation |
|---|---|---|
| K01–K07 | Existing geometry/compactness/limit modules and fourth-power algebra; new same-side zero lemma | Full arbitrary Jordan chord-space embedding, square-free null-area translation proof and exact global clearance in common definitions |
| K08–K21 / C4-A | Existing conformal, winding, phase, return, cap arithmetic and supporting Lean modules; paper-level analytic dependencies | External theorem applicability, conformal boundary action extraction on actual Γ, paired winding, genuine passage and connector continuation; several candidate estimates remain unaudited |
| K22–K24 | New c4c_exchange_zero / c4c_phase_levels formalize scalar IVT given lift | Construct global phase lift and swap law, compute generator action and lift-degree zero |
| K25–K49 | Existing discrete parity and compactness support; not a formal proof of localized gate degree | Relative mod-two incidence, excision, clopen partition component selection, endpoint index product, exact triple continuation and essential loop |
| K50–K61 | New c4c_action_identity, c4c_diagonal_jacobians, c4c_side_jacobians; algebra only | Polygon approximation and exact triple-loop PL extraction, degree/winding formula and bank localization |
| K62–K67 | c4c_covariance_lower, c4c_indicator_difference, Jacobians | Area formula, tangent covariance integration, rectifiable theorem implication, actual strip/rectangle winding identities and limits |
| K68–K78 | c4c_antipodal_separation, square algebra | Sweep degrees, normalized separator, essential-loop rotation matching, signed transport and model audits |
| K79–K82 | c4c_local_radial_gaps is a rational sufficient bound (not sharp irrational statement), c4c_action_identity | Parameter cuts, actual path primitives, chord-closed action and transfer |
| K83–K90 | c4c_layer_quantization, c4c_affine_second_difference | Global action modulo area, graph face boundary switching, threshold cancellation and nongeneric perturbation, countermodel audit |
| K91–K93 | c4c_integer_rounding, c4c_envelope, layer quantization | All-layer sum, exterior support/hull and finite-disk approximation limits |
| K94–K96 | No new formal winding extraction | Actual paired winding transfer, spurious winding model and controlled approximation requirement |
| C4-C compact classes | c4c_four_point_rational_certificate verifies numerical inequalities, NOT full hierarchy | Arzelà–Ascoli, dyadic inverse limit and threshold/clearance extension, finite semialgebraic encoding |
| C4-C exchange certificate | c4c_checker_margin, scalar exchange zero; separately Python exact arithmetic checker | Formal checker correctness end-to-end and phase lift, refinement completeness, all-profile exhaustion |
| C4-C barriers | c4c_graph_strip, c4c_graph_straddle, c4c_borderline_tent, c4c_two_barriers, scalar IVT | Möbius band/double cover definitions, relative parity cycle construction and alternation; full graph chart interpretation, sharp tent rigidity |
| C4-C phase spectrum | c4c_phase_levels | Global lift and odd-loop incidence of level sets, same-point and alternating collapse |
 
Priority: first obtain a green exact-head Lean build, then formalize the shared core definitions and topology rather than adding only algebraic corollaries. Use explicit hypotheses for any still-unproved bridge; never turn them into axioms or claim the full theorem. Do not remove existing research or declare K01–K96 verified from arithmetic support alone. No paid compute or external credits requested.
