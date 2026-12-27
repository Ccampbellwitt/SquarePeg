import SquarePeg.BalancedCoverage
import SquarePeg.TurnLabels

/-! # A preferred lift of the angle between ordered diagonals

The second coordinate changes sign as a real number when the vertices
advance one place. Its zero selects a positive quarter turn, even before
requiring the two diagonals to have a common midpoint.
-/

noncomputable section
namespace SquarePeg.PreferredShape
open Set Real Exchange AlignedIncidence ChartBundle PolygonChart
  InvariantFour BalancedContinuum

variable {γ : ℝ → ℂ} {q : Four}

abbrev Ordered := TurnLabels.Ordered

def preferred (D : ChartData γ) (q : Four) : ℂ :=
  ⟨imbalance q, D.χ q.1.2 q.2.2 - D.χ q.1.1 q.2.1 +
    (D.χ q.1.1 q.1.2 - D.χ q.1.2 q.1.1 + 1/2) - 1/4⟩

theorem preferred_re (D : ChartData γ) (p : Four) :
    (preferred D p).re = imbalance p := rfl

theorem ordered_rot (D : ChartData γ) (hq : Ordered γ q) : Ordered γ (rot q) :=
  TurnLabels.ordered_rot D hq

theorem continuous_preferred (D : ChartData γ) :
    ContinuousOn (preferred D) {q | Ordered γ q} := by
  let S := {p : Four | Ordered γ p}
  have pair (x y : Four → ℂ) (cx : Continuous x) (cy : Continuous y)
      (h : ∀ p ∈ S, x p ∈ range γ ∧ y p ∈ range γ ∧ x p ≠ y p) :
      ContinuousOn (fun p => D.χ (x p) (y p)) S := by
    refine D.χcont.comp (f := fun p => (x p,y p)) (cx.prodMk cy).continuousOn ?_
    exact fun p hp => ⟨D.ext_range (h p hp).1,(h p hp).2⟩
  have bc := pair (fun p => p.1.2) (fun p => p.2.2) (by fun_prop) (by fun_prop) (by
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨mem_range_self _, mem_range_self _, D.inj b c (by linarith) (by linarith)⟩)
  have ad := pair (fun p => p.1.1) (fun p => p.2.1) (by fun_prop) (by fun_prop) (by
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨mem_range_self _, mem_range_self _, D.inj a d (by linarith) (by linarith)⟩)
  have ab := pair (fun p => p.1.1) (fun p => p.1.2) (by fun_prop) (by fun_prop) (by
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨mem_range_self _, mem_range_self _, D.inj a b hab (by linarith)⟩)
  have ba := pair (fun p => p.1.2) (fun p => p.1.1) (by fun_prop) (by fun_prop) (by
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨mem_range_self _, mem_range_self _, (D.inj a b hab (by linarith)).symm⟩)
  have ci : ContinuousOn (fun p => (preferred D p).im) S :=
    ((bc.sub ad).add ((ab.sub ba).add continuousOn_const)).sub continuousOn_const
  have cr : Continuous (fun p => (preferred D p).re) := by
    change Continuous imbalance
    unfold imbalance firstDiag secondDiag
    fun_prop
  have cm : ContinuousOn (fun p => ((preferred D p).re : ℂ) +
      ((preferred D p).im : ℂ) * Complex.I) S :=
    (Complex.continuous_ofReal.comp cr).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn ci).mul continuousOn_const)
  simpa only [Complex.re_add_im] using cm

theorem preferred_rot (D : ChartData γ) (hq : Ordered γ q) :
    preferred D (rot q) = -preferred D q := by
  apply Complex.ext
  · exact imbalance_rot q
  · obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
    simp only [preferred, rot, Complex.neg_im]
    linarith only [D.gap_eq hab (by linarith),D.gap_eq hbd (by linarith),
      D.gap_eq (show a < d by linarith) (by linarith)]

private theorem lift_chord (D : ChartData γ) {a d : ℝ}
    (had : a < d) (hda : d < a+1) :
    Circle.exp (2 * π * (D.χ (γ a) (γ d) + a)) = bearing (γ d - γ a) := by
  rw [mul_add,Circle.exp_add,D.χlift _ (D.ext_range (mem_range_self a)) d
    (D.inj a d had hda), D.param, div_mul_cancel]

/-- The full angle in turns before subtracting the preferred quarter. -/
theorem exp_angle (D : ChartData γ) (hq : Ordered γ q) :
    Circle.exp (2 * π * ((preferred D q).im + 1/4)) =
      bearing (secondDiag q) / bearing (firstDiag q) := by
  obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
  have hangle : (preferred D ((γ a,γ b),(γ d,γ c))).im + 1/4 =
      (D.χ (γ b) (γ c) + b) - (D.χ (γ a) (γ d) + a) := by
    simp only [preferred]
    linarith only [D.gap_eq hab (by linarith)]
  simp only [secondDiag, firstDiag]
  rw [hangle,mul_sub,Circle.exp_sub,
    lift_chord D (show b < c by linarith) (by linarith),
    lift_chord D (show a < d by linarith) (by linarith)]

theorem positive_quarter (D : ChartData γ) (hq : Ordered γ q)
    (hi : (preferred D q).im = 0) :
    ∃ t : ℝ, 0 < t ∧ secondDiag q = (t : ℂ) * (Complex.I * firstDiag q) := by
  have h := exp_angle D hq
  rw [hi, show 2 * π * (0 + 1/4) = π/2 by ring] at h
  have e := (div_eq_iff_eq_mul.mp h.symm)
  have hb := congrArg (fun z : Circle => (z : ℂ)) e
  change (bearing (secondDiag q) : ℂ) =
    ((Circle.exp (π/2) * bearing (firstDiag q) : Circle) : ℂ) at hb
  rw [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I] at hb
  have hn : firstDiag q ≠ 0 ∧ secondDiag q ≠ 0 := by
    obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
    exact ⟨sub_ne_zero.mpr (D.inj a d (by linarith) (by linarith)).symm,
      sub_ne_zero.mpr (D.inj b c (by linarith) (by linarith)).symm⟩
  have normArg (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z :=
    Complex.norm_mul_exp_arg_mul_I _
  have h1 : 0 < ‖firstDiag q‖ := norm_pos_iff.mpr hn.1
  have h2 : 0 < ‖secondDiag q‖ := norm_pos_iff.mpr hn.2
  refine ⟨‖secondDiag q‖ / ‖firstDiag q‖, div_pos h2 h1, ?_⟩
  rw [Complex.ofReal_div]
  have hne := Complex.ofReal_ne_zero.mpr h1.ne'
  calc
    secondDiag q = (‖secondDiag q‖ : ℂ) * (bearing (secondDiag q) : ℂ) :=
      (normArg _).symm
    _ = ((‖secondDiag q‖ : ℂ) / (‖firstDiag q‖ : ℂ)) *
        (Complex.I * ((‖firstDiag q‖ : ℂ) * (bearing (firstDiag q) : ℂ))) := by
      rw [hb]
      field_simp
      ring
    _ = _ := by rw [normArg]

theorem preferred_ne (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hq : Ordered γ q) (hz : defect q = 0) : preferred D q ≠ 0 := by
  intro h
  have he : ‖firstDiag q‖ ^ 2 - ‖secondDiag q‖ ^ 2 = 0 := congrArg Complex.re h
  have hi : (preferred D q).im = 0 := congrArg Complex.im h
  obtain ⟨t,ht,et⟩ := positive_quarter D hq hi
  have hlen := congrArg norm et
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht] at hlen
  have hlen' : ‖secondDiag q‖ = ‖firstDiag q‖ :=
    le_antisymm (le_of_sq_le_sq (by linarith only [he]) (norm_nonneg _))
      (le_of_sq_le_sq (by linarith only [he]) (norm_nonneg _))
  obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
  have hnz : firstDiag ((γ a,γ b),(γ d,γ c)) ≠ 0 :=
    sub_ne_zero.mpr (D.inj a d (by linarith) (by linarith)).symm
  have ht1 : t = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hnz)
    rw [one_mul, ← hlen, hlen']
  rw [ht1,Complex.ofReal_one,one_mul] at et
  apply hn
  apply square_of_centered_diagonals (G := range γ) (Q := γ a) (C := γ b)
    (M := γ d) (B := γ c) (mem_range_self a) (mem_range_self b)
    (mem_range_self d) (mem_range_self c) hnz et
  simp only [defect] at hz
  linear_combination hz

end SquarePeg.PreferredShape
end
