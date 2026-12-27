import SquarePeg.TurnLabels

/-!
# A one-sided turn bound at an interior disk contact

As viewed from another curve point, the segment from the center to the
contact stays strictly within a quarter turn of the direction to the center.
The interior chart keeps track of the real turn along this segment. The
center gives a continuous reference direction even at the contact itself.
-/

noncomputable section
namespace SquarePeg.InteriorTurn
open Set Real ChartBundle AlignedIncidence TurnLabels
open scoped ComplexConjugate

variable {γ : ℝ → ℂ} {t : ℝ}

/-- An open disk in the positive region with contact at `γ t`. -/
def BallAt (γ : ℝ → ℂ) (D : ChartData γ) (t : ℝ) : Prop :=
  ∃ P : ℂ, 0 < ‖P - γ t‖ ∧ ∀ Z : ℂ, ‖Z - P‖ < ‖P - γ t‖ → 0 < D.ρ Z

/-- A quarter turn would make the two sight lines perpendicular, impossible
when the second point is no farther from the center than the observer. -/
private theorem no_quarter (D : ChartData γ) {X P Z : ℂ} (hx : X ∈ range γ)
    (hp : 0 ≤ D.ρ P) (hz : 0 ≤ D.ρ Z) (hxp : X ≠ P) (hxz : X ≠ Z)
    (hle : ‖Z - P‖ ≤ ‖X - P‖) : |D.ψ X Z - D.ψ X P| ≠ 1/4 := by
  intro he
  have hcos : cos (2 * π * (D.ψ X Z - D.ψ X P)) = 0 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1/4)).mp he with e | e
    · rw [e, show 2 * π * (1/4) = π/2 by ring, cos_pi_div_two]
    · rw [e, show 2 * π * (-(1/4)) = -(π/2) by ring, cos_neg, cos_pi_div_two]
  have ratio : Circle.exp (2 * π * (D.ψ X Z - D.ψ X P)) =
      bearing (Z-X) / bearing (P-X) := by
    rw [mul_sub, Circle.exp_sub, D.ψlift X hx Z hz hxz,
      D.ψlift X hx P hp hxp, div_div_div_cancel_right]
  have rad (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
  have h : (Z-X) * conj (P-X) = ((‖Z-X‖ * ‖P-X‖ : ℝ) : ℂ) *
      (Circle.exp (2 * π * (D.ψ X Z - D.ψ X P)) : ℂ) := by
    rw [ratio, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.ofReal_mul]
    conv_lhs => rw [← rad (Z-X), ← rad (P-X)]
    rw [map_mul, Complex.conj_ofReal]
    ring
  have e := congrArg Complex.re h
  rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    hcos, mul_zero, Complex.mul_re, Complex.conj_re, Complex.conj_im] at e
  have h₁ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have h₂ := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz))
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at e h₁ h₂
  linarith only [e, h₁, h₂]

/-- Moving the target along a radius makes no full turns in the lift. -/
private theorem radial (D : ChartData γ) {P B X : ℂ} (hb : B ∈ range γ)
    (hp : 0 < ‖P - B‖) (ball : ∀ Z : ℂ, ‖Z - P‖ < ‖P - B‖ → 0 < D.ρ Z)
    (hx : X ∈ range γ) (hne : X ≠ B) : |D.χ X B - D.ψ X P| < 1/4 := by
  let Z : ℝ → ℂ := fun r => P + r • (B - P)
  have z₀ : Z 0 = P := by simp [Z]
  have z₁ : Z 1 = B := by simp [Z]
  have hx₀ := (D.ρboundary X).mpr hx
  have hle : ‖P - B‖ ≤ ‖X - P‖ := le_of_not_gt fun h => (ball X h).ne hx₀.symm
  have hz : ∀ r ∈ Icc (0 : ℝ) 1,
      0 ≤ D.ρ (Z r) ∧ X ≠ Z r ∧ ‖Z r - P‖ ≤ ‖X - P‖ := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hr'
    · rw [z₁, norm_sub_rev B P, (D.ρboundary B).mpr hb]
      exact ⟨le_rfl, hne, hle⟩
    have near : ‖Z r - P‖ < ‖P - B‖ := by
      rw [show Z r - P = r • (B - P) by simp [Z], norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr.1, norm_sub_rev B P]
      exact mul_lt_of_lt_one_left hp hr'
    have hρ := ball _ near
    exact ⟨hρ.le, fun e => hρ.ne ((congrArg D.ρ e).symm.trans hx₀).symm, near.le.trans hle⟩
  have hc : ContinuousOn (fun r => D.ψ X (Z r)) (Icc (0 : ℝ) 1) := by
    refine D.ψcont.comp (f := fun r => (X,Z r)) (by unfold Z; fun_prop) ?_
    exact fun r hr => ⟨hx, (hz r hr).1, (hz r hr).2.1⟩
  have hc' : ContinuousOn (fun r => |D.ψ X (Z r) - D.ψ X P|) (Icc (0 : ℝ) 1) :=
    (hc.sub continuousOn_const).abs
  by_contra! h
  rw [← D.agree hx hb hne] at h
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc zero_le_one hc'
    (show (1/4 : ℝ) ∈ Icc |D.ψ X (Z 0) - D.ψ X P| |D.ψ X (Z 1) - D.ψ X P| from
      ⟨by rw [z₀, sub_self, abs_zero]; norm_num, by rw [z₁]; exact h⟩)
  have h₀ := hz 0 (left_mem_Icc.mpr zero_le_one)
  rw [z₀] at h₀
  exact no_quarter D hx h₀.1 (hz r hr).1 h₀.2.1 (hz r hr).2.1 (hz r hr).2.2 he

/-- At an interior disk contact, every positive upper bound on the real
turn holds for all sufficiently short incoming and outgoing parameter gaps. -/
theorem cut_lt (D : ChartData γ) (h : BallAt γ D t) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ a d : ℝ, t-η < a → a < t → t < d → d < t+η →
      ∀ C : ℂ, turn D ((γ a,γ t),(γ d,C)) < ε := by
  obtain ⟨P, hp, ball⟩ := h
  have hρ := ball P (by simpa using hp)
  have hc : Continuous (fun s => D.ψ (γ s) P) := by
    refine D.ψcont.comp_continuous (f := fun s => (γ s,P))
      (D.cont.prodMk continuous_const) ?_
    intro s
    exact ⟨mem_range_self s, hρ.le, fun e => hρ.ne ((D.ρboundary P).mpr ⟨s,e⟩).symm⟩
  have cf : Continuous (fun s => s + D.ψ (γ s) P) := continuous_id.add hc
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x := t))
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
  have ra := abs_lt.mp (radial D (mem_range_self t) hp ball
    (mem_range_self a) (D.inj a t hat hta))
  have rd := abs_lt.mp (radial D (mem_range_self t) hp ball
    (mem_range_self d) (D.inj t d htd hdt).symm)
  rw [turn_eq D hat hta]
  unfold chordLift
  linarith only [ca.1, cd.2, ra.1, rd.2, D.gap_eq htd hdt]

/-- A short pair of chords at an interior disk contact turns strictly
less than a positive quarter turn. The fourth vertex is arbitrary. -/
theorem cut (D : ChartData γ) (h : BallAt γ D t) :
    ∃ η : ℝ, 0 < η ∧ ∀ a d : ℝ, t-η < a → a < t → t < d → d < t+η →
      ∀ C : ℂ, turn D ((γ a,γ t),(γ d,C)) < 1/4 :=
  cut_lt D h (by norm_num)

end SquarePeg.InteriorTurn
