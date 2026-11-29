import SquarePeg

/-!
# Review checks for v0.0.1

Not part of the library: CI runs this file with `lake env lean scripts/lean/ReviewChecks.lean`
after `lake build`. It does two things.

1. `#audit_squarepeg_axioms` walks every user-facing declaration (compiler auxiliaries
   such as `_cstage2` are skipped) of every `SquarePeg.*` module in the
   compiled environment and fails if any is an `axiom` or depends on an axiom other than
   `propext`, `Classical.choice` and `Quot.sound` (so in particular on `sorryAx`).
2. Two small theorems that make a finding of `docs/review-v0.0.1.md` precise:
   `UniformChartRegularAt` (in `CollapseExceptional.lean`) measures slopes against the
   x-axis, so whether a point is "exceptional" depends on the coordinate frame. A diagonal
   line is exceptional at every point, the same line turned horizontal at none.
-/

open Lean Elab Command in
/-- Fail unless every `SquarePeg.*` declaration uses only the three standard axioms. -/
elab "#audit_squarepeg_axioms" : command => do
  let env ← getEnv
  let allowed : NameSet :=
    (NameSet.empty.insert ``propext).insert ``Classical.choice |>.insert ``Quot.sound
  let mut nMods := 0
  let mut nDecls := 0
  let mut nThms := 0
  let mut bad : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`SquarePeg).isPrefixOf mod do continue
    nMods := nMods + 1
    for c in env.header.moduleData[i]!.constNames do
      -- skip compiler auxiliaries such as `_cstage2`, `_closed_1`, `_spec_2`
      if c.isInternal then continue
      let some ci := env.find? c | continue
      nDecls := nDecls + 1
      if ci matches .thmInfo _ then nThms := nThms + 1
      if ci matches .axiomInfo _ then bad := bad.push s!"axiom declared: {c}"
      for a in (← collectAxioms c) do
        unless allowed.contains a do bad := bad.push s!"{c} depends on {a}"
  if bad.isEmpty then
    logInfo m!"axiom audit passed: {nMods} SquarePeg modules, {nDecls} declarations \
      ({nThms} theorems), all within propext, Classical.choice, Quot.sound"
  else
    throwError m!"axiom audit failed:\n{String.intercalate "\n" bad.toList}"

#audit_squarepeg_axioms

namespace SquarePeg.Review

/-- A diagonal line `y - x = const` is uniform-chart exceptional at each of its points. -/
theorem diagonal_line_exceptional (p : Point) :
    p ∈ UniformChartExceptional (fun _ => {q : Point | q.y - q.x = p.y - p.x}) := by
  show ¬ UniformChartRegularAt _ p
  rintro ⟨region, L, hopen, hpr, hL, hev⟩
  obtain ⟨n, hn⟩ := hev.exists
  have hgraph : GraphLipschitz ({q : Point | q.y - q.x = p.y - p.x} ∩ region) L := hn
  let φ : ℝ → Point := fun s => ⟨p.x + s, p.y + s⟩
  have hφ : Continuous φ := by
    apply continuous_induced_rng.2
    exact (continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)
  have hφ0 : φ 0 = p := by
    cases p
    simp [φ]
  have h0 : (0 : ℝ) ∈ φ ⁻¹' region := by
    show φ 0 ∈ region
    rw [hφ0]
    exact hpr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hφ) 0 h0
  have hhalf : ε / 2 ∈ φ ⁻¹' region := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hmem : ∀ s : ℝ, φ s ∈ {q : Point | q.y - q.x = p.y - p.x} := by
    intro s
    show (p.y + s) - (p.x + s) = p.y - p.x
    ring
  have key := hgraph (φ (ε / 2)) ⟨hmem _, hhalf⟩ (φ 0) ⟨hmem _, h0⟩
  have hy : (φ (ε / 2)).y - (φ 0).y = ε / 2 := by
    show (p.y + ε / 2) - (p.y + 0) = ε / 2
    ring
  have hx : (φ (ε / 2)).x - (φ 0).x = ε / 2 := by
    show (p.x + ε / 2) - (p.x + 0) = ε / 2
    ring
  rw [hy, hx, abs_of_pos (by linarith)] at key
  nlinarith

/-- The same line turned horizontal, `y = const`, is regular at every point (`L = 0`). -/
theorem horizontal_line_regular (c : ℝ) (p : Point) :
    UniformChartRegularAt (fun _ => {q : Point | q.y = c}) p := by
  refine ⟨Set.univ, 0, isOpen_univ, Set.mem_univ _, by norm_num, ?_⟩
  refine Filter.Eventually.of_forall fun _ => ?_
  intro q hq r hr
  have h1 : q.y = c := hq.1
  have h2 : r.y = c := hr.1
  rw [h1, h2, sub_self, abs_zero, zero_mul]

end SquarePeg.Review
