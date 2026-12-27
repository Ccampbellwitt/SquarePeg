import SquarePeg.SweepExits

/-!
# Projected signs at the two ends of the long-side sweep

If AB points strictly west and BD strictly down in the chosen coordinates,
the relative direction cannot be a negative quarter turn. On a connected
family containing a principal rectangle this fixes a full turn interval
for the real angle. At equal lengths the dot product then determines the
ordering of the two remaining projected components.
-/

noncomputable section
namespace SquarePeg.ProjectedAngles
open Set Real Exchange ChartBundle InvariantFour TurnLabels MeanCorner
  LongSweep AlignedIncidence

variable {γ : ℝ → ℂ} {q : Four}

def west (w : ℂ) (q : Four) : ℝ := -(w * side q).re

def fall (w : ℂ) (q : Four) : ℝ := -(w * side q).im

def shift (w : ℂ) (q : Four) : ℝ := (w * side (rot q)).re

def drop (w : ℂ) (q : Four) : ℝ := -(w * side (rot q)).im

private theorem negative_quarter {u : ℝ} (hu : u = -(1/4) ∨ u = 3/4) :
    (Circle.exp (2 * π * u) : ℂ) = -Complex.I := by
  have h : (Circle.exp (-(π/2)) : ℂ) = -Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rcases hu with rfl | rfl
  · rwa [show 2 * π * (-(1/4)) = -(π/2) by ring]
  rw [show 2 * π * (3/4) = -(π/2) + 2 * π by ring,
    Circle.exp_add, Circle.exp_two_pi, mul_one, h]

/-- A negative quarter turn would make the second vector point upward. -/
private theorem exclude (D : ChartData γ) (ha : Allowed D q) {w : ℂ}
    (hp : 0 < west w q) (hh : 0 < drop w q)
    (he : meanLift D q = -(1/4) ∨ meanLift D q = 3/4) : False := by
  have e : bearing (side (rot q)) =
      Circle.exp (2 * π * meanLift D q) * bearing (side q) := by
    apply div_eq_iff_eq_mul.mp
    rw [meanLift_eq_turn D ha.2.2.1, exp_turn D ha.1]
  have rad (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
  have v : (‖side q‖ : ℂ) * (w * side (rot q)) =
      (‖side (rot q)‖ : ℂ) * (-(Complex.I * (w * side q))) := by
    conv_lhs => rhs; rw [← rad (side (rot q)), e, Circle.coe_mul, negative_quarter he]
    conv_rhs => rhs; rw [← rad (side q)]
    ring
  have vi := congrArg Complex.im v
  rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.neg_im, Complex.I_mul_im] at vi
  have pos : 0 < ‖side (rot q)‖ * west w q :=
    mul_pos (norm_pos_iff.mpr (side_ne D (ordered_rot D ha.1))) hp
  have pos' := mul_pos (norm_pos_iff.mpr (side_ne D ha.1)) hh
  unfold west at pos
  unfold drop at pos'
  linarith only [pos,pos',vi]

theorem angles (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    {w : ℂ} {S : Set Four} (ks : IsConnected S) (ok : ∀ q ∈ S, Allowed D q)
    (hp : ∀ q ∈ S, 0 < west w q) (hh : ∀ q ∈ S, 0 < drop w q)
    (rect : ∃ q ∈ S, Shape D q PrincipalSweep.mid) :
    ∀ q ∈ S, meanLift D q ∈ Ioo (-(1/4) : ℝ) (3/4) := by
  obtain ⟨m,hm,sm⟩ := rect
  have hr := SweepExits.rectangle D hn (ok m hm) sm
  have em : meanLift D m = 1/4 := (meanLift_eq_turn D hr.1).trans hr.2.2.1
  have c : ContinuousOn (meanLift D) S :=
    (continuous_meanLift D).mono (fun x hx => (ok x hx).1)
  intro p h
  constructor
  · by_contra! le
    obtain ⟨z,hz,ez⟩ := ks.isPreconnected.intermediate_value h hm c
      (show -(1/4 : ℝ) ∈ Icc (meanLift D p) (meanLift D m) from ⟨le,by rw [em]; norm_num⟩)
    exact exclude D (ok z hz) (hp z hz) (hh z hz) (Or.inl ez)
  · by_contra! le
    obtain ⟨z,hz,ez⟩ := ks.isPreconnected.intermediate_value hm h c
      (show (3/4 : ℝ) ∈ Icc (meanLift D m) (meanLift D p) from ⟨by rw [em]; norm_num,le⟩)
    exact exclude D (ok z hz) (hp z hz) (hh z hz) (Or.inr ez)

/-- With equal side lengths and positive west and drop components,
the projected dot product is a positive multiple of the component difference. -/
private theorem comparison {p m x h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (eq : p^2 + m^2 = x^2 + h^2) :
    (0 < m*h - p*x → x < m) ∧ (m*h - p*x < 0 → m < x) := by
  have e : (m*h - p*x) * (2*(p+h)) = (m-x)*((p+h)^2 + (m+x)^2) := by
    linear_combination -(m+x) * eq
  have a := mul_pos (by norm_num : (0:ℝ) < 2) (add_pos hp hh)
  have b := add_pos_of_pos_of_nonneg (sq_pos_of_pos (add_pos hp hh)) (sq_nonneg (m+x))
  constructor
  · intro pos
    have u := mul_pos pos a
    rw [e] at u
    exact sub_pos.mp ((mul_pos_iff_of_pos_right b).mp u)
  · intro neg
    have u := mul_neg_of_neg_of_pos neg a
    rw [e, ← neg_pos, ← neg_mul] at u
    exact sub_neg.mp (neg_pos.mp ((mul_pos_iff_of_pos_right b).mp u))

theorem projected_dot (w : ℂ) (q : Four) :
    fall w q * drop w q - west w q * shift w q = Complex.normSq w * sideDot q := by
  simp only [fall, drop, west, shift, sideDot, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

theorem equal_components (w : ℂ) (he : ‖side (rot q)‖ = ‖side q‖) :
    west w q ^ 2 + fall w q ^ 2 = shift w q ^ 2 + drop w q ^ 2 := by
  have h : ‖w * side q‖ ^ 2 = ‖w * side (rot q)‖ ^ 2 := by rw [norm_mul,norm_mul,he]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
  simpa only [west,fall,shift,drop,pow_two,neg_mul_neg] using h

private theorem projected_cos (D : ChartData γ) (ha : Allowed D q) {w : ℂ}
    (hp : 0 < west w q) : ∃ k : ℝ, 0 < k ∧
      fall w q * drop w q - west w q * shift w q = k * cos (2 * π * meanLift D q) := by
  have hw : w ≠ 0 := by intro e; simp [west,e] at hp
  refine ⟨Complex.normSq w * (‖side q‖ * ‖side (rot q)‖),
    mul_pos (Complex.normSq_pos.mpr hw) (mul_pos (norm_pos_iff.mpr (side_ne D ha.1))
      (norm_pos_iff.mpr (side_ne D (ordered_rot D ha.1)))),?_⟩
  rw [projected_dot, sideDot_eq D ha.1, meanLift_eq_turn D ha.2.2.1]
  simp only [mul_assoc]

theorem signs (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    {w : ℂ} {S : Set Four} (ks : IsConnected S) (ok : ∀ q ∈ S, Allowed D q)
    (hp : ∀ q ∈ S, 0 < west w q) (hh : ∀ q ∈ S, 0 < drop w q)
    (rect : ∃ q ∈ S, Shape D q PrincipalSweep.mid) :
    (∀ q ∈ S, Shape D q 0 → shift w q < fall w q) ∧
    (∀ q ∈ S, Shape D q 1 → fall w q < shift w q) := by
  have bounds := angles D hn ks ok hp hh rect
  constructor
  · intro p h s
    obtain ⟨eq,lt⟩ := SweepExits.lower D hn (ok p h) s
    have c : 0 < cos (2 * π * meanLift D p) := by
      apply cos_pos_of_mem_Ioo
      exact ⟨by linarith only [mul_lt_mul_of_pos_left (bounds p h).1 two_pi_pos],
        by linarith only [mul_lt_mul_of_pos_left lt two_pi_pos]⟩
    obtain ⟨k,hk,e⟩ := projected_cos D (ok p h) (hp p h)
    apply (comparison (hp p h) (hh p h) (equal_components w eq)).1
    rw [e]
    exact mul_pos hk c
  · intro p h s
    obtain ⟨eq,gt⟩ := SweepExits.upper D hn (ok p h) s
    have c : cos (2 * π * meanLift D p) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt
        (by linarith only [mul_lt_mul_of_pos_left gt two_pi_pos])
        (by linarith only [mul_lt_mul_of_pos_left (bounds p h).2 two_pi_pos])
    obtain ⟨k,hk,e⟩ := projected_cos D (ok p h) (hp p h)
    apply (comparison (hp p h) (hh p h) (equal_components w eq)).2
    rw [e]
    exact mul_neg_of_pos_of_neg hk c

end SquarePeg.ProjectedAngles
