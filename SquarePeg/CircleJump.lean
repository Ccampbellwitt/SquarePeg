import SquarePeg.MovingVertex

/-! The corner probe on a round circle cannot change its lifted phase
relative to the positive real cut when both endpoints avoid the first
quadrant. This includes the case where the two predictions hit together. -/

noncomputable section
namespace SquarePeg.CircleJump
open Set Real Support AlignedIncidence SideIndex
open scoped unitInterval

/-- Translating both ends of a chord by its quarter turn preserves
the difference of their squared distances from any center. -/
theorem radius_difference (o b u : ℂ) :
    Complex.normSq (first b u - o) - Complex.normSq (second b u - o) =
      Complex.normSq (b - o) - Complex.normSq (u - o) := by
  simp only [Complex.normSq_apply, first, second, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

variable {o : ℂ} {r : ℝ} {ρ : ℂ → ℝ}

/-- The predicted corners have the same radius. If the real reading
vanishes, the imaginary reading must vanish too. -/
theorem simultaneous (zero : ∀ z, ρ z = 0 ↔ ‖z - o‖ = r)
    {b u : ℂ} (hb : ‖b - o‖ = r) (hu : ‖u - o‖ = r) :
    ρ (first b u) = 0 ↔ ρ (second b u) = 0 := by
  have e := radius_difference o b u
  rw [← Complex.sq_norm (b - o), ← Complex.sq_norm (u - o), hb, hu, sub_self] at e
  rw [zero, zero, Complex.norm_def, Complex.norm_def (second b u - o), sub_eq_zero.mp e]

private theorem readings {z : ℂ} {t : ℝ} (hit : bearing z = Circle.exp t) :
    z.re = ‖z‖ * cos t ∧ z.im = ‖z‖ * sin t := by
  have k := Exchange.radial z
  rw [hit, Circle.coe_exp] at k
  constructor
  · simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re k.symm
  · simpa [Complex.mul_im, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im k.symm

/-- At a joint zero the convention for the bearing gives 1, never i. -/
theorem avoid_vertical (zero : ∀ z, ρ z = 0 ↔ ‖z - o‖ = r)
    {b u : ℂ} (hb : ‖b - o‖ = r) (hu : ‖u - o‖ = r) :
    bearing (probe ρ b u) ≠ Circle.exp (π / 2) := by
  intro hit
  have h := (readings hit).1
  rw [cos_pi_div_two, mul_zero, (probe_coords _ _ _).1] at h
  have z : probe ρ b u = 0 := by
    apply Complex.ext
    · exact (probe_coords _ _ _).1.trans h
    · exact (probe_coords _ _ _).2.trans ((simultaneous zero hb hu).mp h)
  rw [z] at hit
  have k := congrArg (fun v : Circle => (v : ℂ).re) hit
  simp [bearing, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at k

private theorem avoid_quarter {z : ℂ} (neg : z.re < 0 ∨ z.im < 0)
    (t : ℝ) (ht : t ∈ Icc 0 (π / 2)) : bearing z ≠ Circle.exp t := by
  intro hit
  obtain ⟨a,b⟩ := readings hit
  rcases neg with h | h
  · rw [a] at h
    exact not_le_of_gt h (mul_nonneg (norm_nonneg _) (cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1, pi_pos], ht.2⟩))
  · rw [b] at h
    exact not_le_of_gt h (mul_nonneg (norm_nonneg _) (sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [ht.2, pi_pos])))

/-- Both marks may move. The continuity of a hypothetical lift suffices,
including at any joint zeros of the probe. -/
theorem no_changes (zero : ∀ z, ρ z = 0 ↔ ‖z - o‖ = r)
    {B U : I → ℂ} (hb : ∀ t, ‖B t - o‖ = r) (hu : ∀ t, ‖U t - o‖ = r)
    (ends : ∀ t : I, t = 0 ∨ t = 1 →
      ρ (first (B t) (U t)) < 0 ∨ ρ (second (B t) (U t)) < 0) :
    ¬ Changes (fun t => bearing (probe ρ (B t) (U t))) 0 1 := by
  rintro ⟨L,cl,el,jump⟩
  let z := fun t => bearing (probe ρ (B t) (U t))
  have cz : ContinuousOn z (Icc 0 1) :=
    (Circle.exp.continuous.comp_continuousOn cl).congr (fun t ht => (el t ht).symm)
  have eq (t : I) (ht : t ∈ Icc 0 1) : Circle.exp (-L t) = 1 / z t := by
    rw [Circle.exp_neg, el t ht, one_div]
  have avoid (t : I) (ht : t = 0 ∨ t = 1) :
      ∀ a ∈ Icc 0 (π / 2), z t ≠ Circle.exp a := by
    apply avoid_quarter
    rw [(probe_coords _ _ _).1, (probe_coords _ _ _).2]
    exact ends t ht
  have diff : -L 0 + cut 0 (z 0) ≠ -L 1 + cut 0 (z 1) := by
    intro e
    apply jump
    change L 0 - cut 0 (z 0) = L 1 - cut 0 (z 1)
    linarith
  obtain ⟨t,_,hit⟩ := quarter_hit isPreconnected_Icc cz cl.neg eq
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (avoid 0 (.inl rfl)) (avoid 1 (.inr rfl)) diff ⟨by positivity, le_rfl⟩
  exact avoid_vertical zero (hb t) (hu t) hit

/-- The right, low, separation and high hypotheses of the extended-arc
construction already preclude its initial jump on a circle. -/
theorem no_extended_jump (zero : ∀ z, ρ z = 0 ↔ ‖z - o‖ = r)
    {b : ℂ} {U : I → ℂ} (hb : ‖b - o‖ = r) (hu : ∀ t, ‖U t - o‖ = r)
    {D H η : ℝ} (strip : ∀ z, 0 ≤ ρ z → z.re ≤ D)
    (ceiling : ∀ z, 0 ≤ ρ z → z.im ≤ H)
    (right : (U 0).re = D) (low : (U 0).im < b.im)
    (sep : η ≤ (U 1).re - b.re) (high : H < (U 1).im + η) :
    ¬ Changes (fun t => bearing (probe ρ b (U t))) 0 1 := by
  apply no_changes (B := fun _ => b) zero (fun _ => hb) hu
  intro t ht
  right
  by_contra! h
  rcases ht with rfl | rfl
  · have k := strip _ h
    simp [second] at k
    linarith
  · have k := ceiling _ h
    simp [second] at k
    linarith

end SquarePeg.CircleJump
