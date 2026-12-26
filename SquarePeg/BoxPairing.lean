import SquarePeg.OuterFold

/-!
# Box pairing theorem or optimized profile search

Twentieth pass (December 24).  Pass 19 reduced the
`NoExtra`-compatible sign-incoherence question to branch
pairing in box normal form: profiles `γ x = α + i φ`,
`γ y = ξ + i h` with `ψ = -ξ`, locus the fibre product
`φ x = ψ y`, pivot sign `α x - h y`, and `NoExtra` exactly
`α ≠ h` at level points with `x ∈ (b, r)` or `y ∈ (c, t)`
away from the wall parents `L = (b, c)`, `R = (r, t)`.
Random profile search had found separated designs readily
but every one violated the exact `NoExtra` sign condition,
suggesting separated sign plus `NoExtra` might force
coherent pairing in the box.

Pass criteria, stated in advance.  Close (theorem):
separated sign plus `NoExtra` forces one half of the level
component to connect the wall parents.  Kill (search): an
admissible separated profile design, verified exactly.
Conditional: exact extra hypothesis named and shown
sufficient.

Verdict: kill.  The box pairing theorem is false as
stated.  Below is an explicit piecewise-linear profile
design on `[0, 9]` with marks `b = 3`, `r = 6`, `c = 4`,
`t = 7`, wall parents `L = (3, 4)`, `R = (6, 7)`, and an
outer wall point `E = (2, 2)`, satisfying `NoExtra` in the
strong wing-disjointness form
(`boxNoExtra_counterexample`: the only level points with
`α = h` are `L`, `E`, `R`), with `L, R` joined by an
explicit polygonal path in the locus whose sign is
negative on the `L`-to-`E` leg and positive on the
`E`-to-`R` leg (`boxPath_mem_locus`), yet `L` isolated in
the nonnegative half and `R` isolated in the nonpositive
half (`boxL_isolated_nonneg`, `boxR_isolated_nonpos`), so
neither half contains a preconnected set joining `L` to
`R` (`box_counterexample`).  The profile arcs
`x ↦ (φ x, α x)` and `y ↦ (ψ y, h y)` are also injective
on `[0, 9]` (`boxA_injective`, `boxB_injective`), so
within-arc `γ`-injectivity and the Jordan property of the
wing arcs do not salvage the theorem.  Optimized search
(random sampling plus annealing on violation depth and on
forbidden-region margin) found no admissible separated
design; the admissible design is rare and was constructed
by hand, which explains the pass-19 search evidence
without supporting the theorem.

Mechanism: at fixed level `λ < 0` the branch ordering is
`A`-left below `B`-branches below `A`-right, while for
`λ > 0` the `B`-left branch lies below `A`-wing.
Rectangularity of the fibre product creates the positive
leg by cross-pairing; access order forces the negative
leg first.  The Jordan curve formed by the wing arcs
separates the profile plane, not the configuration space
`{(x, y) : φ x = ψ y}`.

Conditional salvage: a wing-box route -- a path in the
locus staying in `[b, r] × [c, t]` and avoiding the wall
parents in its interior -- has constant sign by `NoExtra`
and IVT (`sign_constant_of_wingBox_path`); in particular
`λ`-monotone wings would suffice.  That route is exactly
the clean arc of pass 19, which the package does not
supply.

Caveat on genuine realization: after the affine change
`φ, ψ ↦ (14/25)(φ, ψ)`, `α, h ↦ 1 - (α, h)/75` the
design meets the mark normalizations `γ b = 1`,
`γ c = i`, `γ r = R`, `γ s = i R` with
`R = 24/25 + 7i/25`, and pivot displacement is small
enough for parent order after parameter rescaling
(paper-level exact checks).  But the `γ` arcs
`x ↦ α + i φ` and `y ↦ -ψ + i h` cross each other, so
cross-arc disjointness fails for this design, and the
sector/prediction-interior bundle is not constructed.
Whether a genuine curve realizes `UnitPair + NoExtra`
with sign-incoherent maximal component therefore remains
open; what is killed is the box pairing theorem from
separated sign plus `NoExtra` alone.  Route (2), C4, and
ROOT remain open.
-/

noncomputable section
namespace SquarePeg.BoxPairing
open Set Real OuterFold

/-- Box locus: fibre product of the two level profiles. -/
def boxLocus (φ ψ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | φ p.1 = ψ p.2}

/-- Box sign: pivot displacement `α x - h y`. -/
def boxSign (α h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  α p.1 - h p.2

/-- `NoExtra` in the box, on parameter domains `X, Y`:
every level point with `α = h` is a wall parent or outer
in both coordinates. -/
def BoxNoExtra (φ α ψ h : ℝ → ℝ) (b r c t : ℝ)
    (X Y : Set ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, φ x = ψ y → α x = h y →
    (x, y) = (b, c) ∨ (x, y) = (r, t) ∨
      (x ∉ Ioo b r ∧ y ∉ Ioo c t)

/-- Conditional salvage: a wing-box route has constant
sign.  A path in the locus staying in the wing box
`[b, r] × [c, t]`, avoiding the wall parents in its
interior, cannot change sign: a sign zero in the interior
would be a level point with `α = h` in the wing box,
which `NoExtra` restricts to the wall parents and the
cross-corners `(b, t)`, `(r, c)`, and the cross-corners
force the two wall values `(φ, α)` to coincide. -/
theorem sign_constant_of_wingBox_path
    {φ α ψ h : ℝ → ℝ} {b r c t : ℝ}
    {γ : ℝ → ℝ × ℝ}
    (hα : Continuous α) (hh : Continuous h)
    (hγ : ContinuousOn γ (Icc 0 1))
    (hZ : ∀ τ ∈ Icc 0 1, φ (γ τ).1 = ψ (γ τ).2)
    (hbox : ∀ τ ∈ Icc 0 1,
      (γ τ).1 ∈ Icc b r ∧ (γ τ).2 ∈ Icc c t)
    (h0 : γ 0 = (b, c)) (h1 : γ 1 = (r, t))
    (hAvoid : ∀ τ ∈ Ioo 0 1,
      γ τ ≠ (b, c) ∧ γ τ ≠ (r, t))
    (hLevL : φ b = ψ c) (hLevR : φ r = ψ t)
    (hL : α b = h c) (hR : α r = h t)
    (hPQ : (φ b, α b) ≠ (φ r, α r))
    (hNoExtra : BoxNoExtra φ α ψ h b r c t
      (Icc b r) (Icc c t)) :
    (∀ τ ∈ Icc 0 1, 0 ≤ α (γ τ).1 - h (γ τ).2) ∨
    (∀ τ ∈ Icc 0 1, α (γ τ).1 - h (γ τ).2 ≤ 0) := by
  set f : ℝ → ℝ := fun τ => α (γ τ).1 - h (γ τ).2 with hf
  have hfcont : ContinuousOn f (Icc 0 1) :=
    (hα.comp_continuousOn
      (continuous_fst.comp_continuousOn hγ)).sub
      (hh.comp_continuousOn
        (continuous_snd.comp_continuousOn hγ))
  have hf0 : f 0 = 0 := by simp [hf, h0, hL]
  have hf1 : f 1 = 0 := by simp [hf, h1, hR]
  have hfne : ∀ τ ∈ Ioo 0 1, f τ ≠ 0 := by
    intro τ hτ hfτ
    have hτI : τ ∈ Icc 0 1 := ⟨hτ.1.le, hτ.2.le⟩
    have hsign : α (γ τ).1 = h (γ τ).2 := by
      have h' := hfτ; simp [hf] at h'; linarith
    obtain hcase | hcase | ⟨hx, hy⟩ :=
      hNoExtra _ (hbox τ hτI).1 _ (hbox τ hτI).2
        (hZ τ hτI) hsign
    · exact (hAvoid τ hτ).1 hcase
    · exact (hAvoid τ hτ).2 hcase
    · obtain ⟨hx1, hx2⟩ := (hbox τ hτI).1
      obtain ⟨hy1, hy2⟩ := (hbox τ hτI).2
      have hxb : (γ τ).1 = b ∨ (γ τ).1 = r := by
        by_contra hcon
        push_neg at hcon
        exact hx ⟨lt_of_le_of_ne hx1 (Ne.symm hcon.1),
          lt_of_le_of_ne hx2 hcon.2⟩
      have hyc : (γ τ).2 = c ∨ (γ τ).2 = t := by
        by_contra hcon
        push_neg at hcon
        exact hy ⟨lt_of_le_of_ne hy1 (Ne.symm hcon.1),
          lt_of_le_of_ne hy2 hcon.2⟩
      have hlev := hZ τ hτI
      rcases hxb with hxb | hxb <;> rcases hyc with hyc | hyc
      · exact (hAvoid τ hτ).1 (Prod.ext hxb hyc)
      · apply hPQ
        rw [hxb, hyc] at hlev hsign
        exact Prod.ext (hlev.trans hLevR.symm)
          (hsign.trans hR.symm)
      · apply hPQ
        rw [hxb, hyc] at hlev hsign
        exact Prod.ext (hLevL.trans hlev.symm)
          (hL.trans hsign.symm)
      · exact (hAvoid τ hτ).2 (Prod.ext hxb hyc)
  by_cases hpos : ∃ τ ∈ Ioo 0 1, 0 < f τ
  · left
    obtain ⟨τ1, hτ1, hfτ1⟩ := hpos
    intro τ hτ
    by_contra hneg
    push_neg at hneg
    have hτI : τ ∈ Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne hτ.1 ?_, lt_of_le_of_ne hτ.2 ?_⟩
      · rintro rfl; have h' : f 0 < 0 := hneg; rw [hf0] at h'; exact lt_irrefl 0 h'
      · rintro rfl; have h' : f 1 < 0 := hneg; rw [hf1] at h'; exact lt_irrefl 0 h'
    rcases lt_trichotomy τ1 τ with hlt | heq | hgt
    · obtain ⟨σ, hσ, hfσ⟩ :=
        intermediate_value_Icc' hlt.le
          (hfcont.mono (Icc_subset_Icc hτ1.1.le hτI.2.le))
          (show (0 : ℝ) ∈ Icc (f τ) (f τ1) from
            ⟨hneg.le, hfτ1.le⟩)
      exact hfne σ ⟨lt_of_lt_of_le hτ1.1 hσ.1,
        lt_of_le_of_lt hσ.2 hτI.2⟩ hfσ
    · rw [heq] at hfτ1; linarith [show f τ < 0 from hneg]
    · obtain ⟨σ, hσ, hfσ⟩ :=
        intermediate_value_Icc hgt.le
          (hfcont.mono (Icc_subset_Icc hτI.1.le hτ1.2.le))
          (show (0 : ℝ) ∈ Icc (f τ) (f τ1) from
            ⟨hneg.le, hfτ1.le⟩)
      exact hfne σ ⟨lt_of_lt_of_le hτI.1 hσ.1,
        lt_of_le_of_lt hσ.2 hτ1.2⟩ hfσ
  · right
    intro τ hτ
    by_cases hτI : τ ∈ Ioo 0 1
    · by_contra hneg
      push_neg at hneg
      exact hpos ⟨τ, hτI, hneg⟩
    · have : τ = 0 ∨ τ = 1 := by
        simp only [mem_Ioo, not_and, not_lt] at hτI
        rcases le_or_lt τ 0 with h | h
        · exact Or.inl (le_antisymm h hτ.1)
        · exact Or.inr (le_antisymm hτ.2 (hτI h))
      rcases this with rfl | rfl
      · show f 0 ≤ 0; rw [hf0]
      · show f 1 ≤ 0; rw [hf1]

/-- Rewrite `max (t - k) 0` terms using interval bounds
in context, for piecewise-linear ramp profiles. -/
macro "pl_rw" : tactic => `(tactic| repeat (first
  | rw [max_eq_left (by linarith : (0 : ℝ) ≤ _)]
  | rw [max_eq_right (by linarith : _ ≤ (0 : ℝ))]))

theorem split_Icc9 {z : ℝ} (hz : z ∈ Icc 0 9) :
    z ∈ Icc 0 1 ∨ z ∈ Icc 1 2 ∨ z ∈ Icc 2 3 ∨
    z ∈ Icc 3 4 ∨ z ∈ Icc 4 5 ∨ z ∈ Icc 5 6 ∨
    z ∈ Icc 6 7 ∨ z ∈ Icc 7 8 ∨ z ∈ Icc 8 9 := by
  obtain ⟨h0, h9⟩ := hz
  rcases le_or_lt z 1 with h | h
  · exact Or.inl ⟨h0, h⟩
  rcases le_or_lt z 2 with h2 | h2
  · exact Or.inr (Or.inl ⟨h.le, h2⟩)
  rcases le_or_lt z 3 with h3 | h3
  · exact Or.inr (Or.inr (Or.inl ⟨h2.le, h3⟩))
  rcases le_or_lt z 4 with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.le, h4⟩)))
  rcases le_or_lt z 5 with h5 | h5
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h4.le, h5⟩))))
  rcases le_or_lt z 6 with h6 | h6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h5.le, h6⟩)))))
  rcases le_or_lt z 7 with h7 | h7
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨h6.le, h7⟩))))))
  rcases le_or_lt z 8 with h8 | h8
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨h7.le, h8⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨h8.le, h9⟩)))))))

/-- Counterexample level profile `φ`, piecewise linear
through `(-4,-3,-1,0,1,3,1/2,-2,-4,-2)` at `x = 0..9`. -/
def boxPhi (t : ℝ) : ℝ := -4 + max t 0 + max (t - 1) 0
  - max (t - 2) 0 + max (t - 4) 0 - (9 / 2) * max (t - 5) 0
  + (1 / 2) * max (t - 7) 0 + 4 * max (t - 8) 0

/-- Counterexample sign profile `α`, through
`(-2,-1,-2,0,1,2,3,5,5,4)`. -/
def boxAlpha (t : ℝ) : ℝ := -2 + max t 0
  - 2 * max (t - 1) 0 + 3 * max (t - 2) 0 - max (t - 3) 0
  + max (t - 6) 0 - 2 * max (t - 7) 0 - max (t - 8) 0

/-- Counterexample level profile `ψ`, through
`(3,1,-1,-2,0,-1,-3,1/2,-2,0)`. -/
def boxPsi (t : ℝ) : ℝ := 3 - 2 * max t 0 + max (t - 2) 0
  + 3 * max (t - 3) 0 - 3 * max (t - 4) 0 - max (t - 5) 0
  + (11 / 2) * max (t - 6) 0 - 6 * max (t - 7) 0
  + (9 / 2) * max (t - 8) 0

/-- Counterexample sign profile `h`, through
`(-1,-1,-2,0,0,1,2,3,2,1)`. -/
def boxH (t : ℝ) : ℝ := -1 - max (t - 1) 0
  + 3 * max (t - 2) 0 - 2 * max (t - 3) 0 + max (t - 4) 0
  - 2 * max (t - 7) 0

theorem box_marks :
    boxPhi 3 = 0 ∧ boxAlpha 3 = 0 ∧ boxPsi 4 = 0 ∧
    boxH 4 = 0 ∧ boxPhi 6 = 1 / 2 ∧ boxAlpha 6 = 3 ∧
    boxPsi 7 = 1 / 2 ∧ boxH 7 = 3 ∧
    boxPhi 2 = -1 ∧ boxAlpha 2 = -2 ∧ boxPsi 2 = -1 ∧
    boxH 2 = -2 := by
  unfold boxPhi boxAlpha boxPsi boxH
  norm_num

theorem boxPhi_seg0 {t : ℝ} (ht : t ∈ Icc 0 1) :
    boxPhi t = -4 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPhi_seg1 {t : ℝ} (ht : t ∈ Icc 1 2) :
    boxPhi t = -5 + 2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPhi_seg2 {t : ℝ} (ht : t ∈ Icc 2 3) :
    boxPhi t = -3 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPhi_seg3 {t : ℝ} (ht : t ∈ Icc 3 4) :
    boxPhi t = -3 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPhi_seg4 {t : ℝ} (ht : t ∈ Icc 4 5) :
    boxPhi t = -7 + 2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPhi_seg5 {t : ℝ} (ht : t ∈ Icc 5 6) :
    boxPhi t = (31/2) + (-5/2) * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPhi_seg6 {t : ℝ} (ht : t ∈ Icc 6 7) :
    boxPhi t = (31/2) + (-5/2) * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPhi_seg7 {t : ℝ} (ht : t ∈ Icc 7 8) :
    boxPhi t = 12 + -2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPhi_seg8 {t : ℝ} (ht : t ∈ Icc 8 9) :
    boxPhi t = -20 + 2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPhi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1))]
  ring

theorem boxAlpha_seg0 {t : ℝ} (ht : t ∈ Icc 0 1) :
    boxAlpha t = -2 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxAlpha_seg1 {t : ℝ} (ht : t ∈ Icc 1 2) :
    boxAlpha t = 0 + -1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxAlpha_seg2 {t : ℝ} (ht : t ∈ Icc 2 3) :
    boxAlpha t = -6 + 2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxAlpha_seg3 {t : ℝ} (ht : t ∈ Icc 3 4) :
    boxAlpha t = -3 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxAlpha_seg4 {t : ℝ} (ht : t ∈ Icc 4 5) :
    boxAlpha t = -3 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxAlpha_seg5 {t : ℝ} (ht : t ∈ Icc 5 6) :
    boxAlpha t = -3 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxAlpha_seg6 {t : ℝ} (ht : t ∈ Icc 6 7) :
    boxAlpha t = -9 + 2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxAlpha_seg7 {t : ℝ} (ht : t ∈ Icc 7 8) :
    boxAlpha t = 5 + 0 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxAlpha_seg8 {t : ℝ} (ht : t ∈ Icc 8 9) :
    boxAlpha t = 13 + -1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxAlpha
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1))]
  ring

theorem boxPsi_seg0 {t : ℝ} (ht : t ∈ Icc 0 1) :
    boxPsi t = 3 + -2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPsi_seg1 {t : ℝ} (ht : t ∈ Icc 1 2) :
    boxPsi t = 3 + -2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPsi_seg2 {t : ℝ} (ht : t ∈ Icc 2 3) :
    boxPsi t = 1 + -1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPsi_seg3 {t : ℝ} (ht : t ∈ Icc 3 4) :
    boxPsi t = -8 + 2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPsi_seg4 {t : ℝ} (ht : t ∈ Icc 4 5) :
    boxPsi t = 4 + -1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPsi_seg5 {t : ℝ} (ht : t ∈ Icc 5 6) :
    boxPsi t = 9 + -2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPsi_seg6 {t : ℝ} (ht : t ∈ Icc 6 7) :
    boxPsi t = -24 + (7/2) * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPsi_seg7 {t : ℝ} (ht : t ∈ Icc 7 8) :
    boxPsi t = 18 + (-5/2) * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxPsi_seg8 {t : ℝ} (ht : t ∈ Icc 8 9) :
    boxPsi t = -18 + 2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxPsi
  rw [max_eq_left (le_trans (by norm_num) h1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1))]
  ring

theorem boxH_seg0 {t : ℝ} (ht : t ∈ Icc 0 1) :
    boxH t = -1 + 0 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxH_seg1 {t : ℝ} (ht : t ∈ Icc 1 2) :
    boxH t = 0 + -1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxH_seg2 {t : ℝ} (ht : t ∈ Icc 2 3) :
    boxH t = -6 + 2 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxH_seg3 {t : ℝ} (ht : t ∈ Icc 3 4) :
    boxH t = 0 + 0 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxH_seg4 {t : ℝ} (ht : t ∈ Icc 4 5) :
    boxH t = -4 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxH_seg5 {t : ℝ} (ht : t ∈ Icc 5 6) :
    boxH t = -4 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxH_seg6 {t : ℝ} (ht : t ∈ Icc 6 7) :
    boxH t = -4 + 1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_right (sub_nonpos.mpr (le_trans h2 (by norm_num)))]
  ring

theorem boxH_seg7 {t : ℝ} (ht : t ∈ Icc 7 8) :
    boxH t = 10 + -1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1))]
  ring

theorem boxH_seg8 {t : ℝ} (ht : t ∈ Icc 8 9) :
    boxH t = 10 + -1 * t := by
  obtain ⟨h1, h2⟩ := ht
  unfold boxH
  rw [max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) h1))]
  ring

/-- `NoExtra` for the counterexample, in strong form:
the only level points with `α = h` in `[0,9]²` are the
wall parents and the outer point `(2, 2)`, so in
particular every such point is a wall parent or outer in
both coordinates.  Proved by unit-interval case analysis:
on each cell both profiles are affine, and linear
arithmetic decides. -/
theorem boxNoExtra_counterexample :
    BoxNoExtra boxPhi boxAlpha boxPsi boxH 3 6 4 7
      (Icc 0 9) (Icc 0 9) := by
  intro x hx y hy hlev hsign
  rcases split_Icc9 hx with hxi | hxi | hxi | hxi | hxi |
      hxi | hxi | hxi | hxi <;>
    rcases split_Icc9 hy with hyi | hyi | hyi | hyi | hyi |
      hyi | hyi | hyi | hyi
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    left; rw [Prod.ext_iff]; show x = 3 ∧ y = 4; constructor <;> linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg0, boxH_seg0, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg1, boxH_seg1, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg2, boxH_seg2, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg3, boxH_seg3, hxi, hyi] at hlev hsign
    left; rw [Prod.ext_iff]; show x = 3 ∧ y = 4; constructor <;> linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    left; rw [Prod.ext_iff]; show x = 3 ∧ y = 4; constructor <;> linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg7, boxH_seg7, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPsi_seg8, boxH_seg8, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg0, boxH_seg0, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg1, boxH_seg1, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg2, boxH_seg2, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg3, boxH_seg3, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg7, boxH_seg7, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPsi_seg8, boxH_seg8, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg0, boxH_seg0, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg1, boxH_seg1, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg2, boxH_seg2, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg3, boxH_seg3, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    right; left; rw [Prod.ext_iff]; show x = 6 ∧ y = 7; constructor <;> linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg7, boxH_seg7, hxi, hyi] at hlev hsign
    right; left; rw [Prod.ext_iff]; show x = 6 ∧ y = 7; constructor <;> linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPsi_seg8, boxH_seg8, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    right; left; rw [Prod.ext_iff]; show x = 6 ∧ y = 7; constructor <;> linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPsi_seg4, boxH_seg4, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPsi_seg5, boxH_seg5, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPsi_seg6, boxH_seg6, hxi, hyi] at hlev hsign
    exfalso; linarith only [hlev, hsign, hxi.1, hxi.2, hyi.1, hyi.2]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]
  · right; right; constructor <;>
          simp only [mem_Ioo, not_and, not_lt] <;>
          intro hlt <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2, hlt]

/-- The `A` profile arc is injective on `[0, 9]`. -/
theorem boxA_injective :
    Set.InjOn (fun x => (boxPhi x, boxAlpha x)) (Icc 0 9) := by
  intro x hx y hy h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  dsimp only at h1 h2
  rcases split_Icc9 hx with hxi | hxi | hxi | hxi | hxi |
      hxi | hxi | hxi | hxi <;>
    rcases split_Icc9 hy with hyi | hyi | hyi | hyi | hyi |
      hyi | hyi | hyi | hyi
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg0, boxAlpha_seg0, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg1, boxAlpha_seg1, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg2, boxAlpha_seg2, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg3, boxAlpha_seg3, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg4, boxAlpha_seg4, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg5, boxAlpha_seg5, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg6, boxAlpha_seg6, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg7, boxAlpha_seg7, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg0, boxAlpha_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg1, boxAlpha_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg2, boxAlpha_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg3, boxAlpha_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg4, boxAlpha_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg5, boxAlpha_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg6, boxAlpha_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg7, boxAlpha_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPhi_seg8, boxAlpha_seg8, boxPhi_seg8, boxAlpha_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]

theorem boxB_injective :
    Set.InjOn (fun y => (boxPsi y, boxH y)) (Icc 0 9) := by
  intro x hx y hy h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  dsimp only at h1 h2
  rcases split_Icc9 hx with hxi | hxi | hxi | hxi | hxi |
      hxi | hxi | hxi | hxi <;>
    rcases split_Icc9 hy with hyi | hyi | hyi | hyi | hyi |
      hyi | hyi | hyi | hyi
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg0, boxH_seg0, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg1, boxH_seg1, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg2, boxH_seg2, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg3, boxH_seg3, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg4, boxH_seg4, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg5, boxH_seg5, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg6, boxH_seg6, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg7, boxH_seg7, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg0, boxH_seg0, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg1, boxH_seg1, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg2, boxH_seg2, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg3, boxH_seg3, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg4, boxH_seg4, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg5, boxH_seg5, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg6, boxH_seg6, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg7, boxH_seg7, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]
  · simp only [boxPsi_seg8, boxH_seg8, boxPsi_seg8, boxH_seg8, hxi, hyi] at h1 h2
    linarith only [h1, h2, hxi.1, hxi.2, hyi.1, hyi.2]

/-- First coordinate of the polygonal path in the locus
from `L = (3, 4)` through `E = (2, 2)` to `R = (6, 7)`,
piecewise linear through the vertices at integer
parameters `0..16`. -/
def boxPathX (τ : ℝ) : ℝ := 3 - max τ 0
  + (1 / 2) * max (τ - 1) 0 + max (τ - 2) 0
  + (1 / 2) * max (τ - 3) 0 - (1 / 5) * max (τ - 6) 0
  - (3 / 5) * max (τ - 7) 0 + (2 / 5) * max (τ - 8) 0
  - (1 / 5) * max (τ - 9) 0 - (6 / 5) * max (τ - 10) 0
  + (6 / 5) * max (τ - 11) 0 + (1 / 10) * max (τ - 13) 0
  - max (τ - 14) 0 - (1 / 2) * max (τ - 15) 0

/-- Second coordinate of the polygonal path. -/
def boxPathY (τ : ℝ) : ℝ := 4 - (1 / 2) * max τ 0
  - (1 / 2) * max (τ - 2) 0 + (1 / 2) * max (τ - 3) 0
  - (1 / 2) * max (τ - 5) 0 + 2 * max (τ - 6) 0
  - (3 / 4) * max (τ - 7) 0 + (1 / 2) * max (τ - 8) 0
  + (1 / 4) * max (τ - 9) 0 - (1 / 2) * max (τ - 12) 0
  - (3 / 14) * max (τ - 14) 0 + (3 / 7) * max (τ - 15) 0

theorem boxPath_endpoints :
    (boxPathX 0, boxPathY 0) = (3, 4) ∧
    (boxPathX 16, boxPathY 16) = (6, 7) := by
  unfold boxPathX boxPathY
  norm_num

set_option maxHeartbeats 1600000 in
theorem boxPath_continuous :
    Continuous (fun τ => (boxPathX τ, boxPathY τ)) := by
  unfold boxPathX boxPathY
  continuity

theorem split_Icc16 {τ : ℝ} (hτ : τ ∈ Icc 0 16) :
    τ ∈ Icc 0 1 ∨ τ ∈ Icc 1 2 ∨ τ ∈ Icc 2 3 ∨
    τ ∈ Icc 3 4 ∨ τ ∈ Icc 4 5 ∨ τ ∈ Icc 5 6 ∨
    τ ∈ Icc 6 7 ∨ τ ∈ Icc 7 8 ∨ τ ∈ Icc 8 9 ∨
    τ ∈ Icc 9 10 ∨ τ ∈ Icc 10 11 ∨ τ ∈ Icc 11 12 ∨
    τ ∈ Icc 12 13 ∨ τ ∈ Icc 13 14 ∨ τ ∈ Icc 14 15 ∨
    τ ∈ Icc 15 16 := by
  obtain ⟨h0, h16⟩ := hτ
  rcases le_or_lt τ 1 with h | h
  · exact Or.inl ⟨h0, h⟩
  rcases le_or_lt τ 2 with h2 | h2
  · exact Or.inr (Or.inl ⟨h.le, h2⟩)
  rcases le_or_lt τ 3 with h3 | h3
  · exact Or.inr (Or.inr (Or.inl ⟨h2.le, h3⟩))
  rcases le_or_lt τ 4 with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.le, h4⟩)))
  rcases le_or_lt τ 5 with h5 | h5
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h4.le, h5⟩))))
  rcases le_or_lt τ 6 with h6 | h6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h5.le, h6⟩)))))
  rcases le_or_lt τ 7 with h7 | h7
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨h6.le, h7⟩))))))
  rcases le_or_lt τ 8 with h8 | h8
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨h7.le, h8⟩)))))))
  rcases le_or_lt τ 9 with h9 | h9
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8.le, h9⟩))))))))
  rcases le_or_lt τ 10 with h10 | h10
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h9.le, h10⟩)))))))))
  rcases le_or_lt τ 11 with h11 | h11
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h10.le, h11⟩))))))))))
  rcases le_or_lt τ 12 with h12 | h12
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h11.le, h12⟩)))))))))))
  rcases le_or_lt τ 13 with h13 | h13
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨h12.le, h13⟩))))))))))))
  rcases le_or_lt τ 14 with h14 | h14
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨h13.le, h14⟩)))))))))))))
  rcases le_or_lt τ 15 with h15 | h15
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨h14.le, h15⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨h15.le, h16⟩))))))))))))))

set_option maxHeartbeats 3200000 in
/-- The polygonal path lies in the locus, with sign
nonpositive on the `L`-to-`E` leg (`τ ≤ 3`, where
`τ = 3` is `E = (2, 2)`) and nonnegative on the
`E`-to-`R` leg.  Each piece lies in one profile segment
in each coordinate, so all four profiles are affine on
it. -/
theorem boxPath_mem_locus {τ : ℝ} (hτ : τ ∈ Icc 0 16) :
    boxPhi (boxPathX τ) = boxPsi (boxPathY τ) ∧
    (τ ≤ 3 → boxAlpha (boxPathX τ) - boxH (boxPathY τ)
      ≤ 0) ∧
    (3 ≤ τ → 0 ≤ boxAlpha (boxPathX τ)
      - boxH (boxPathY τ)) := by
  rcases split_Icc16 hτ with hτi | hτi | hτi | hτi |
      hτi | hτi | hτi | hτi | hτi | hτi | hτi | hτi |
      hτi | hτi | hτi | hτi
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = 3 + -1 * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = 4 + (-1/2) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = 0 + -1 * τ := by
      rw [boxPhi_seg2 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = 0 + -1 * τ := by
      rw [boxPsi_seg3 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = 0 + -2 * τ := by
      rw [boxAlpha_seg2 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = 0 := by
      rw [boxH_seg3 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (5/2) + (-1/2) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = 4 + (-1/2) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = 0 + -1 * τ := by
      rw [boxPhi_seg1 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = 0 + -1 * τ := by
      rw [boxPsi_seg3 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = (-5/2) + (1/2) * τ := by
      rw [boxAlpha_seg1 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = 0 := by
      rw [boxH_seg3 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (1/2) + (1/2) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = 5 + -1 * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = -4 + 1 * τ := by
      rw [boxPhi_seg1 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = -4 + 1 * τ := by
      rw [boxPsi_seg2 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = (-1/2) + (-1/2) * τ := by
      rw [boxAlpha_seg1 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = 4 + -2 * τ := by
      rw [boxH_seg2 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = -1 + 1 * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = (7/2) + (-1/2) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = -4 + 1 * τ := by
      rw [boxPhi_seg2 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = -4 + 1 * τ := by
      rw [boxPsi_seg1 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = -8 + 2 * τ := by
      rw [boxAlpha_seg2 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = (-7/2) + (1/2) * τ := by
      rw [boxH_seg1 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = -1 + 1 * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = (7/2) + (-1/2) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = -4 + 1 * τ := by
      rw [boxPhi_seg3 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = -4 + 1 * τ := by
      rw [boxPsi_seg1 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = -4 + 1 * τ := by
      rw [boxAlpha_seg3 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = (-7/2) + (1/2) * τ := by
      rw [boxH_seg1 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = -1 + 1 * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = 6 + -1 * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = -9 + 2 * τ := by
      rw [boxPhi_seg4 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = -9 + 2 * τ := by
      rw [boxPsi_seg0 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = -4 + 1 * τ := by
      rw [boxAlpha_seg4 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = -1 := by
      rw [boxH_seg0 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (1/5) + (4/5) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = -6 + 1 * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = 15 + -2 * τ := by
      rw [boxPhi_seg5 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = 15 + -2 * τ := by
      rw [boxPsi_seg0 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = (-14/5) + (4/5) * τ := by
      rw [boxAlpha_seg5 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = -1 := by
      rw [boxH_seg0 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (22/5) + (1/5) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = (-3/4) + (1/4) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = (9/2) + (-1/2) * τ := by
      rw [boxPhi_seg5 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = (9/2) + (-1/2) * τ := by
      rw [boxPsi_seg1 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = (7/5) + (1/5) * τ := by
      rw [boxAlpha_seg5 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = (3/4) + (-1/4) * τ := by
      rw [boxH_seg1 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (6/5) + (3/5) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = (-19/4) + (3/4) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = (25/2) + (-3/2) * τ := by
      rw [boxPhi_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = (25/2) + (-3/2) * τ := by
      rw [boxPsi_seg1 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = (-33/5) + (6/5) * τ := by
      rw [boxAlpha_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = (19/4) + (-3/4) * τ := by
      rw [boxH_seg1 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = 3 + (2/5) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = -7 + 1 * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = 8 + -1 * τ := by
      rw [boxPhi_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = 8 + -1 * τ := by
      rw [boxPsi_seg2 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = -3 + (4/5) * τ := by
      rw [boxAlpha_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = -20 + 2 * τ := by
      rw [boxH_seg2 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = 15 + (-4/5) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = -7 + 1 * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = -22 + 2 * τ := by
      rw [boxPhi_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = -22 + 2 * τ := by
      rw [boxPsi_seg3 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = 21 + (-8/5) * τ := by
      rw [boxAlpha_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = 0 := by
      rw [boxH_seg3 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (9/5) + (2/5) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = -7 + 1 * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = 11 + -1 * τ := by
      rw [boxPhi_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = 11 + -1 * τ := by
      rw [boxPsi_seg4 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = (-27/5) + (4/5) * τ := by
      rw [boxAlpha_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = -11 + 1 * τ := by
      rw [boxH_seg4 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (9/5) + (2/5) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = -1 + (1/2) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = 11 + -1 * τ := by
      rw [boxPhi_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = 11 + -1 * τ := by
      rw [boxPsi_seg5 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = (-27/5) + (4/5) * τ := by
      rw [boxAlpha_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = -5 + (1/2) * τ := by
      rw [boxH_seg5 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (1/2) + (1/2) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = -1 + (1/2) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num))), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = 11 + -1 * τ := by
      rw [boxPhi_seg7 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = 11 + -1 * τ := by
      rw [boxPsi_seg5 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = 5 := by
      rw [boxAlpha_seg7 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = -5 + (1/2) * τ := by
      rw [boxH_seg5 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = (29/2) + (-1/2) * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hY : boxPathY τ = 2 + (2/7) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_right (sub_nonpos.mpr (le_trans hτ2 (by norm_num)))]; ring
    have hPhi : boxPhi (boxPathX τ) = -17 + 1 * τ := by
      rw [boxPhi_seg7 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = -17 + 1 * τ := by
      rw [boxPsi_seg6 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = 5 := by
      rw [boxAlpha_seg7 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = -2 + (2/7) * τ := by
      rw [boxH_seg6 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩
  · obtain ⟨hτ1, hτ2⟩ := hτi
    have hX : boxPathX τ = 22 + -1 * τ := by
      unfold boxPathX; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1))]; ring
    have hY : boxPathY τ = (-31/7) + (5/7) * τ := by
      unfold boxPathY; rw [max_eq_left (le_trans (by norm_num) hτ1), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1)), max_eq_left (sub_nonneg.mpr (le_trans (by norm_num) hτ1))]; ring
    have hPhi : boxPhi (boxPathX τ) = (-79/2) + (5/2) * τ := by
      rw [boxPhi_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hPsi : boxPsi (boxPathY τ) = (-79/2) + (5/2) * τ := by
      rw [boxPsi_seg6 (by rw [hY]; constructor <;> linarith), hY]; ring
    have hAlpha : boxAlpha (boxPathX τ) = 35 + -2 * τ := by
      rw [boxAlpha_seg6 (by rw [hX]; constructor <;> linarith), hX]; ring
    have hH : boxH (boxPathY τ) = (-59/7) + (5/7) * τ := by
      rw [boxH_seg6 (by rw [hY]; constructor <;> linarith), hY]; ring
    refine ⟨by rw [hPhi, hPsi], fun h3 => by
      rw [hAlpha, hH]; linarith, fun h3 => by
      rw [hAlpha, hH]; linarith⟩

/-- `L = (3, 4)` is isolated in the nonnegative half of
the locus: in `(2, 4) × (3, 5)`, points with `x > 3`
have `φ x > 0 ≥ ψ y`, and points with `x ≤ 3` in the
locus have sign `α x - h y < 0` unless `(x, y) = L`. -/
theorem boxL_isolated_nonneg {p : ℝ × ℝ}
    (hp : p ∈ boxLocus boxPhi boxPsi)
    (hs : 0 ≤ boxSign boxAlpha boxH p)
    (hbox : p ∈ Ioo 2 4 ×ˢ Ioo 3 5) : p = (3, 4) := by
  obtain ⟨hx1, hx2⟩ := hbox.1
  obtain ⟨hy1, hy2⟩ := hbox.2
  have hlev : boxPhi p.1 = boxPsi p.2 := hp
  have hsign : 0 ≤ boxAlpha p.1 - boxH p.2 := hs
  rcases le_or_lt p.1 3 with hxi | hxi <;>
    rcases le_or_lt p.2 4 with hyi | hyi
  · rw [boxPhi_seg2 ⟨hx1.le, hxi⟩, boxPsi_seg3 ⟨hy1.le, hyi⟩] at hlev
    rw [boxAlpha_seg2 ⟨hx1.le, hxi⟩, boxH_seg3 ⟨hy1.le, hyi⟩] at hsign
    rw [Prod.ext_iff]; show p.1 = 3 ∧ p.2 = 4
    constructor <;> linarith only [hlev, hsign, hx1, hx2, hy1, hy2, hxi, hyi]
  · rw [boxPhi_seg2 ⟨hx1.le, hxi⟩, boxPsi_seg4 ⟨hyi.le, hy2.le⟩] at hlev
    rw [boxAlpha_seg2 ⟨hx1.le, hxi⟩, boxH_seg4 ⟨hyi.le, hy2.le⟩] at hsign
    rw [Prod.ext_iff]; show p.1 = 3 ∧ p.2 = 4
    constructor <;> linarith only [hlev, hsign, hx1, hx2, hy1, hy2, hxi, hyi]
  · rw [boxPhi_seg3 ⟨hxi.le, hx2.le⟩, boxPsi_seg3 ⟨hy1.le, hyi⟩] at hlev
    rw [boxAlpha_seg3 ⟨hxi.le, hx2.le⟩, boxH_seg3 ⟨hy1.le, hyi⟩] at hsign
    rw [Prod.ext_iff]; show p.1 = 3 ∧ p.2 = 4
    constructor <;> linarith only [hlev, hsign, hx1, hx2, hy1, hy2, hxi, hyi]
  · rw [boxPhi_seg3 ⟨hxi.le, hx2.le⟩, boxPsi_seg4 ⟨hyi.le, hy2.le⟩] at hlev
    rw [boxAlpha_seg3 ⟨hxi.le, hx2.le⟩, boxH_seg4 ⟨hyi.le, hy2.le⟩] at hsign
    rw [Prod.ext_iff]; show p.1 = 3 ∧ p.2 = 4
    constructor <;> linarith only [hlev, hsign, hx1, hx2, hy1, hy2, hxi, hyi]

/-- `R = (6, 7)` is isolated in the nonpositive half of
the locus: in `(5, 7) × (6, 8)`, points with `x < 6`
have `φ x > 1 / 2 ≥ ψ y`, and points with `x ≥ 6` in
the locus have sign `α x - h y > 0` unless
`(x, y) = R`. -/
theorem boxR_isolated_nonpos {p : ℝ × ℝ}
    (hp : p ∈ boxLocus boxPhi boxPsi)
    (hs : boxSign boxAlpha boxH p ≤ 0)
    (hbox : p ∈ Ioo 5 7 ×ˢ Ioo 6 8) : p = (6, 7) := by
  obtain ⟨hx1, hx2⟩ := hbox.1
  obtain ⟨hy1, hy2⟩ := hbox.2
  have hlev : boxPhi p.1 = boxPsi p.2 := hp
  have hsign : boxAlpha p.1 - boxH p.2 ≤ 0 := hs
  rcases le_or_lt p.1 6 with hxi | hxi <;>
    rcases le_or_lt p.2 7 with hyi | hyi
  · rw [boxPhi_seg5 ⟨hx1.le, hxi⟩, boxPsi_seg6 ⟨hy1.le, hyi⟩] at hlev
    rw [boxAlpha_seg5 ⟨hx1.le, hxi⟩, boxH_seg6 ⟨hy1.le, hyi⟩] at hsign
    rw [Prod.ext_iff]; show p.1 = 6 ∧ p.2 = 7
    constructor <;> linarith only [hlev, hsign, hx1, hx2, hy1, hy2, hxi, hyi]
  · rw [boxPhi_seg5 ⟨hx1.le, hxi⟩, boxPsi_seg7 ⟨hyi.le, hy2.le⟩] at hlev
    rw [boxAlpha_seg5 ⟨hx1.le, hxi⟩, boxH_seg7 ⟨hyi.le, hy2.le⟩] at hsign
    rw [Prod.ext_iff]; show p.1 = 6 ∧ p.2 = 7
    constructor <;> linarith only [hlev, hsign, hx1, hx2, hy1, hy2, hxi, hyi]
  · rw [boxPhi_seg6 ⟨hxi.le, hx2.le⟩, boxPsi_seg6 ⟨hy1.le, hyi⟩] at hlev
    rw [boxAlpha_seg6 ⟨hxi.le, hx2.le⟩, boxH_seg6 ⟨hy1.le, hyi⟩] at hsign
    rw [Prod.ext_iff]; show p.1 = 6 ∧ p.2 = 7
    constructor <;> linarith only [hlev, hsign, hx1, hx2, hy1, hy2, hxi, hyi]
  · rw [boxPhi_seg6 ⟨hxi.le, hx2.le⟩, boxPsi_seg7 ⟨hyi.le, hy2.le⟩] at hlev
    rw [boxAlpha_seg6 ⟨hxi.le, hx2.le⟩, boxH_seg7 ⟨hyi.le, hy2.le⟩] at hsign
    rw [Prod.ext_iff]; show p.1 = 6 ∧ p.2 = 7
    constructor <;> linarith only [hlev, hsign, hx1, hx2, hy1, hy2, hxi, hyi]

/-- The box pairing theorem is false: `NoExtra` holds,
the wall parents are joined in the locus, and neither
sign half contains a preconnected set joining them. -/
theorem box_counterexample :
    BoxNoExtra boxPhi boxAlpha boxPsi boxH 3 6 4 7
        (Icc 0 9) (Icc 0 9) ∧
    (∃ Q : Set (ℝ × ℝ), IsPreconnected Q ∧
      Q ⊆ boxLocus boxPhi boxPsi ∧
      (3, 4) ∈ Q ∧ (6, 7) ∈ Q) ∧
    ¬ (∃ Q : Set (ℝ × ℝ), IsPreconnected Q ∧
      Q ⊆ boxLocus boxPhi boxPsi ∩
        {p | 0 ≤ boxSign boxAlpha boxH p} ∧
      (3, 4) ∈ Q ∧ (6, 7) ∈ Q) ∧
    ¬ (∃ Q : Set (ℝ × ℝ), IsPreconnected Q ∧
      Q ⊆ boxLocus boxPhi boxPsi ∩
        {p | boxSign boxAlpha boxH p ≤ 0} ∧
      (3, 4) ∈ Q ∧ (6, 7) ∈ Q) := by
  refine ⟨boxNoExtra_counterexample, ?_, ?_, ?_⟩
  · refine ⟨(fun τ => (boxPathX τ, boxPathY τ)) ''
      Icc 0 16, ?_, ?_, ?_, ?_⟩
    · exact isPreconnected_Icc.image _
        boxPath_continuous.continuousOn
    · rintro p ⟨τ, hτ, rfl⟩
      exact (boxPath_mem_locus hτ).1
    · exact ⟨0, ⟨le_rfl, by norm_num⟩,
        boxPath_endpoints.1⟩
    · exact ⟨16, ⟨by norm_num, le_rfl⟩,
        boxPath_endpoints.2⟩
  · rintro ⟨Q, hpre, hsub, hL, hR⟩
    have hdisj : Q ∩ ((Ioo 2 4 ×ˢ Ioo 3 5) ∩
        ({(3, 4)}ᶜ : Set (ℝ × ℝ))) = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_compl_iff,
        mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hpQ, hpU, hpV⟩
      exact hpV (boxL_isolated_nonneg (hsub hpQ).1
        (hsub hpQ).2 hpU)
    have hcover : Q ⊆ (Ioo 2 4 ×ˢ Ioo 3 5) ∪
        ({(3, 4)}ᶜ : Set (ℝ × ℝ)) := by
      intro p hpQ
      by_cases hp : p = (3, 4)
      · exact Or.inl (by rw [hp]; norm_num)
      · exact Or.inr hp
    rcases isPreconnected_iff_subset_of_disjoint.mp hpre
        _ _ (isOpen_Ioo.prod isOpen_Ioo)
        isOpen_compl_singleton hcover hdisj with hU | hV
    · have := hU hR
      norm_num at this
    · exact hV hL rfl
  · rintro ⟨Q, hpre, hsub, hL, hR⟩
    have hdisj : Q ∩ ((Ioo 5 7 ×ˢ Ioo 6 8) ∩
        ({(6, 7)}ᶜ : Set (ℝ × ℝ))) = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_compl_iff,
        mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hpQ, hpU, hpV⟩
      exact hpV (boxR_isolated_nonpos (hsub hpQ).1
        (hsub hpQ).2 hpU)
    have hcover : Q ⊆ (Ioo 5 7 ×ˢ Ioo 6 8) ∪
        ({(6, 7)}ᶜ : Set (ℝ × ℝ)) := by
      intro p hpQ
      by_cases hp : p = (6, 7)
      · exact Or.inl (by rw [hp]; norm_num)
      · exact Or.inr hp
    rcases isPreconnected_iff_subset_of_disjoint.mp hpre
        _ _ (isOpen_Ioo.prod isOpen_Ioo)
        isOpen_compl_singleton hcover hdisj with hU | hV
    · have := hU hL
      norm_num at this
    · exact hV hR rfl

end SquarePeg.BoxPairing
end
