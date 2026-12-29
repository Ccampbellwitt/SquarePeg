import SquarePeg.ThreeMarks

/-!
# A continuous signed test for the arc containing a fixed mark

The score is the signed determinant for the chord from the second
parameter to the first, positive on the counterclockwise open arc.
Its trigonometric factorization also controls both closed endpoints.
-/

noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support

def score (a : Circle) (p : Pair) : ℝ :=
  ((a / p.2 : Circle) : ℂ).im - ((a / p.1 : Circle) : ℂ).im -
    ((p.1 / p.2 : Circle) : ℂ).im

theorem score_cont (a : Circle) : Continuous (score a) :=
  ((Complex.continuous_im.comp (continuous_coe (continuous_const.div' continuous_snd))).sub
    (Complex.continuous_im.comp (continuous_coe (continuous_const.div' continuous_fst)))).sub
      (Complex.continuous_im.comp (continuous_coe (continuous_fst.div' continuous_snd)))

theorem score_swap (a : Circle) (p : Pair) : score a (p.2,p.1) = -score a p := by
  dsimp only [score]
  rw [← inv_div p.1 p.2,Circle.coe_inv_eq_conj,Complex.conj_im]
  ring

private theorem from_start (u a : Circle) :
    ∃ t ∈ Ico 0 (2*π), a = u * Circle.exp t := by
  refine ⟨-cut 0 (u/a),?_,?_⟩
  · let w := (u/a) / Circle.exp 0 * Circle.exp π
    change -((w : ℂ).arg + 0 - π) ∈ Ico 0 (2*π)
    exact ⟨by linarith [Complex.arg_le_pi (w:ℂ)],
      by linarith [Complex.neg_pi_lt_arg (w:ℂ)]⟩
  · rw [Circle.exp_neg,exp_cut,inv_div,mul_div_cancel]

theorem score_formula (u : Circle) (δ t : ℝ) :
    score (u * Circle.exp t) (u * Circle.exp δ,u) =
      4 * sin (δ/2) * sin (t/2) * sin ((δ-t)/2) := by
  have e : u * Circle.exp t / (u * Circle.exp δ) = Circle.exp (t-δ) := by
    rw [← div_div_div_cancel_right _ _ u,mul_div_cancel_left,mul_div_cancel_left,
      Circle.exp_sub]
  dsimp only [score]
  rw [e,mul_div_cancel_left,mul_div_cancel_left]
  simp only [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  have d : sin δ = 2 * sin (δ/2) * cos (δ/2) := by
    simpa only [mul_div_cancel₀ δ (by norm_num : (2:ℝ) ≠ 0)] using sin_two_mul (δ/2)
  rw [sin_sub_sin,d,show (t-(t-δ))/2 = δ/2 by ring,← mul_sub,cos_sub_cos,
    show ((t+(t-δ))/2 + δ/2)/2 = t/2 by ring,
    show ((t+(t-δ))/2 - δ/2)/2 = -((δ-t)/2) by ring,sin_neg]
  ring

/-- The open counterclockwise arc has positive score. -/
theorem score_pos {δ t : ℝ} (u : Circle) (hi : δ < 2*π) (lo : 0 < t) (lt : t < δ) :
    0 < score (u * Circle.exp t) (u * Circle.exp δ,u) := by
  rw [score_formula]
  exact mul_pos (mul_pos (mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private theorem score_bound {δ t : ℝ} {u : Circle} (d : 0 < δ)
    (hi : t < 2*π) (h : 0 ≤ score (u * Circle.exp t) (u * Circle.exp δ,u)) : t ≤ δ := by
  by_contra! bad
  rw [score_formula] at h
  have a : 0 < sin (δ/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b : 0 < sin (t/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c : sin ((δ-t)/2) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  exact not_le.mpr (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) a) b) c) h

theorem score_zero {a : Circle} {p : Pair} (hp : p ∈ distinct) :
    score a p = 0 ↔ p.1 = a ∨ p.2 = a := by
  rcases p with ⟨v,u⟩
  change v ≠ u at hp
  change score a (v,u) = 0 ↔ v = a ∨ u = a
  obtain ⟨δ,hd,rfl⟩ := from_start u v
  have d : 0 < δ := hd.1.lt_of_ne (by
    intro e
    apply hp
    rw [← e,Circle.exp_zero,mul_one])
  constructor
  · obtain ⟨t,ht,rfl⟩ := from_start u a
    intro h
    rcases ht.1.eq_or_lt with e|lo
    · right
      rw [← e,Circle.exp_zero,mul_one]
    rcases (score_bound d ht.2 h.ge).eq_or_lt with e|lt
    · exact .inl (by rw [e])
    exact False.elim ((score_pos u hd.2 lo lt).ne' h)
  · rintro (rfl|rfl)
    · rw [score_formula,sub_self,zero_div,sin_zero,mul_zero]
    · simpa only [Circle.exp_zero,mul_one,zero_div,sin_zero,mul_zero,zero_mul]
        using score_formula u δ 0

/-- Two different prescribed marks cannot both have nonnegative score
for one sufficiently short forward arc, even at its endpoints. -/
theorem score_separate {a b : Circle} (ne : a ≠ b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ u : Circle,
      0 ≤ score a (u * Circle.exp δ,u) → 0 ≤ score b (u * Circle.exp δ,u) → False := by
  have op : IsOpen {t : ℝ | Circle.exp t ≠ b/a} :=
    isOpen_ne_fun Circle.exp.continuous continuous_const
  obtain ⟨s,sp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds
    (show (0 : ℝ) ∈ {t : ℝ | Circle.exp t ≠ b/a} from
      by simp only [mem_setOf_eq,Circle.exp_zero]; exact (div_ne_one.mpr ne.symm).symm))
  refine ⟨s/2,half_pos sp,?_⟩
  intro δ d ds u ha hb
  obtain ⟨x,hx,ex⟩ := from_start u a
  obtain ⟨y,hy,ey⟩ := from_start u b
  rw [ex] at ha
  rw [ey] at hb
  have xd := score_bound d hx.2 ha
  have yd := score_bound d hy.2 hb
  have close : y-x ∈ Metric.ball (0:ℝ) s := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [hx.1,hy.1]
  apply sub close
  rw [Circle.exp_sub,← div_div_div_cancel_right b a u,ex,ey,
    mul_div_cancel_left,mul_div_cancel_left]

end SquarePeg.Quadrant
