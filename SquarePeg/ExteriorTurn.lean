import SquarePeg.TurnLabels

/-!
# A one-sided turn bound at an exterior disk contact

Move the observer along a radius from the disk center to the point of
contact. Each sight line to another curve point stays within a quarter
turn of its initial direction. Subtracting two exterior chart readings
cancels the observer's reference direction, so the difference cannot
change by half a turn.
-/

noncomputable section
namespace SquarePeg.ExteriorTurn
open Set Real ChartBundle AlignedIncidence TurnLabels
open scoped ComplexConjugate

variable {γ : ℝ → ℂ} {t : ℝ}

/-- An open disk in the negative region with contact at `γ t`. -/
def BallAt (γ : ℝ → ℂ) (D : ChartData γ) (t : ℝ) : Prop :=
  ∃ P : ℂ, 0 < ‖P - γ t‖ ∧ ∀ Z : ℂ, ‖Z - P‖ < ‖P - γ t‖ → D.ρ Z < 0

/-- The sight lines from the center and a point in the closed disk
to the same target outside the open disk make an acute angle or coincide. -/
private theorem bearing_pos {X P Z : ℂ} (hne : Z ≠ X)
    (hle : ‖Z - P‖ ≤ ‖X - P‖) :
    0 < ((bearing (X-P) / bearing (X-Z) : Circle) : ℂ).re := by
  have rad (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
  have h : (X-P) * conj (X-Z) = ((‖X-P‖ * ‖X-Z‖ : ℝ) : ℂ) *
      ((bearing (X-P) / bearing (X-Z) : Circle) : ℂ) := by
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.ofReal_mul]
    conv_lhs => rw [← rad (X-P), ← rad (X-Z)]
    rw [map_mul, Complex.conj_ofReal]
    ring
  have e := congrArg Complex.re h
  rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im] at e
  apply pos_of_mul_pos_right _ (mul_nonneg (norm_nonneg (X-P)) (norm_nonneg (X-Z)))
  rw [← e]
  have h₁ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have h₂ := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

/-- Subtracting two readings cancels the common reference at each observer.
A half turn would force the two changes of bearing to be antipodal. -/
private theorem no_half (D : ChartData γ) {P Z : ℂ} {a d : ℝ}
    (hp : P ∈ D.ext) (hz : Z ∈ D.ext)
    (hpa : P ≠ γ a) (hpd : P ≠ γ d) (hza : Z ≠ γ a) (hzd : Z ≠ γ d)
    (ha : ‖Z - P‖ ≤ ‖γ a - P‖) (hd : ‖Z - P‖ ≤ ‖γ d - P‖) :
    (D.χ P (γ d) - D.χ P (γ a)) - (D.χ Z (γ d) - D.χ Z (γ a)) ≠ 1/2 := by
  intro he
  have e : Circle.exp (2 * π * ((D.χ P (γ d) - D.χ P (γ a)) -
      (D.χ Z (γ d) - D.χ Z (γ a)))) =
      (bearing (γ d-P) / bearing (γ d-Z)) / (bearing (γ a-P) / bearing (γ a-Z)) := by
    rw [mul_sub, mul_sub, mul_sub, Circle.exp_sub, Circle.exp_sub, Circle.exp_sub,
      D.χlift P hp d hpd, D.χlift P hp a hpa, D.χlift Z hz d hzd, D.χlift Z hz a hza,
      div_div_div_cancel_right, div_div_div_cancel_right, div_div_div_comm]
  rw [he, show 2 * π * (1/2) = π by ring, eq_comm, div_eq_iff_eq_mul] at e
  have h := congrArg (fun u : Circle => (u : ℂ).re) e
  dsimp only at h
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul, Complex.neg_re] at h
  linarith only [h, bearing_pos hza ha, bearing_pos hzd hd]

/-- The lifted angle between two targets cannot decrease by half a turn
along the radius. -/
private theorem radial (D : ChartData γ) {P : ℂ} {a d : ℝ}
    (hp : 0 < ‖P - γ t‖) (ball : ∀ Z : ℂ, ‖Z - P‖ < ‖P - γ t‖ → D.ρ Z < 0)
    (ha : γ t ≠ γ a) (hd : γ t ≠ γ d) :
    (D.χ P (γ d) - D.χ P (γ a)) - (D.χ (γ t) (γ d) - D.χ (γ t) (γ a)) < 1/2 := by
  let Z : ℝ → ℂ := fun r => P + r • (γ t - P)
  have z₀ : Z 0 = P := by simp [Z]
  have z₁ : Z 1 = γ t := by simp [Z]
  have hz (s : ℝ) (hne : γ t ≠ γ s) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      Z r ∈ D.ext ∧ Z r ≠ γ s ∧ ‖Z r - P‖ ≤ ‖γ s - P‖ := by
    have hs := (D.ρboundary _).mpr (mem_range_self (f := γ) s)
    have hle : ‖P - γ t‖ ≤ ‖γ s - P‖ := le_of_not_gt fun h => (ball _ h).ne hs
    rcases hr.2.eq_or_lt with rfl | hr'
    · rw [z₁, norm_sub_rev (γ t) P]
      exact ⟨D.ext_range (mem_range_self t), hne, hle⟩
    have near : ‖Z r - P‖ < ‖P - γ t‖ := by
      rw [show Z r - P = r • (γ t - P) by simp [Z], norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr.1, norm_sub_rev (γ t) P]
      exact mul_lt_of_lt_one_left hp hr'
    have hρ := ball _ near
    exact ⟨D.ρoutside _ hρ.le, fun e => hρ.ne ((congrArg D.ρ e).trans hs), near.le.trans hle⟩
  have hc (s : ℝ) (hne : γ t ≠ γ s) :
      ContinuousOn (fun r => D.χ (Z r) (γ s)) (Icc (0 : ℝ) 1) := by
    refine D.χcont.comp (f := fun r => (Z r,γ s)) (by unfold Z; fun_prop) ?_
    exact fun r hr => ⟨(hz s hne r hr).1, mem_range_self s, (hz s hne r hr).2.1⟩
  let f : ℝ → ℝ := fun r =>
    (D.χ P (γ d) - D.χ P (γ a)) - (D.χ (Z r) (γ d) - D.χ (Z r) (γ a))
  have cf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub ((hc d hd).sub (hc a ha))
  by_contra! h
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc zero_le_one cf
    (show (1/2 : ℝ) ∈ Icc (f 0) (f 1) from
      ⟨by simp [f, z₀], by simpa only [f, z₁] using h⟩)
  have h₀ (s : ℝ) (hne : γ t ≠ γ s) : P ∈ D.ext ∧ P ≠ γ s := by
    have hz₀ := hz s hne 0 (left_mem_Icc.mpr zero_le_one)
    rw [z₀] at hz₀
    exact ⟨hz₀.1, hz₀.2.1⟩
  obtain ⟨hext, hza, hla⟩ := hz a ha r hr
  obtain ⟨_, hzd, hld⟩ := hz d hd r hr
  exact no_half D (h₀ a ha).1 hext (h₀ a ha).2 (h₀ d hd).2 hza hzd hla hld he

/-- Both orders, with arbitrary genuine targets. In particular they
can lie on the same side of the observer in a local parameter chart. -/
theorem boundary_change (D : ChartData γ) {P U V : ℂ}
    (hp : 0 < ‖P - γ t‖) (ball : ∀ Z : ℂ, ‖Z - P‖ < ‖P - γ t‖ → D.ρ Z < 0)
    (hu : U ∈ range γ) (hv : V ∈ range γ)
    (nu : γ t ≠ U) (nv : γ t ≠ V) :
    |(D.χ (γ t) U - D.χ (γ t) V) - (D.χ P U - D.χ P V)| < 1/2 := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨d,rfl⟩ := hv
  exact abs_lt.mpr ⟨by linarith only [radial D hp ball nv nu],
    by linarith only [radial D hp ball nu nv]⟩

/-- At an exterior disk contact every negative lower bound on the real turn
holds for all sufficiently short incoming and outgoing parameter gaps. -/
theorem cut_gt (D : ChartData γ) (h : BallAt γ D t) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ a d : ℝ, t-η < a → a < t → t < d → d < t+η →
      ∀ C : ℂ, -ε < turn D ((γ a,γ t),(γ d,C)) := by
  obtain ⟨P, hp, ball⟩ := h
  have hρ := ball P (by simpa using hp)
  have hc : Continuous (fun s => D.χ P (γ s)) := by
    refine D.χcont.comp_continuous (f := fun s => (P,γ s))
      (continuous_const.prodMk D.cont) ?_
    intro s
    exact ⟨D.ρoutside P hρ.le, mem_range_self s,
      fun e => hρ.ne ((D.ρboundary P).mpr ⟨s,e.symm⟩)⟩
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := t))
    (ε/2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro a d ha hat htd hd C
  have small := min_le_left δ (1 : ℝ)
  have unit := min_le_right δ (1 : ℝ)
  have hta : t < a + 1 := by linarith only [ha, unit]
  have hdt : d < t + 1 := by linarith only [hd, unit]
  have ca := close (x := a) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [ha, hat, small, hδ])
  have cd := close (x := d) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hd, htd, small, hδ])
  rw [Real.dist_eq, abs_lt] at ca cd
  have hr := radial D hp ball (D.inj a t hat hta).symm (D.inj t d htd hdt)
  simp only [turn]
  linarith only [ca.2, cd.1, hr]

/-- A short pair of chords at an exterior disk contact turns strictly
more than a negative quarter turn. The fourth vertex is arbitrary. -/
theorem cut (D : ChartData γ) (h : BallAt γ D t) :
    ∃ η : ℝ, 0 < η ∧ ∀ a d : ℝ, t-η < a → a < t → t < d → d < t+η →
      ∀ C : ℂ, -(1/4) < turn D ((γ a,γ t),(γ d,C)) :=
  cut_gt D h (by norm_num)

end SquarePeg.ExteriorTurn
