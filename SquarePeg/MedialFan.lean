import SquarePeg.CenterRays

/-!
# The sector at the missing vertex

Scalar geometry for the genuine triangle at phase zero.
With t the tilt of QA from the negative axis and η the angle
cut out by the nearest disk, the remaining sector has width
strictly greater than 267.5 degrees.
-/
noncomputable section
namespace SquarePeg.MedialFan
open Real CenterRays

variable {u h t η : ℝ}

theorem sin_margin : 1/23 < sin (π/72) := by
  have hk : √2 < 141422/100000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hm : √3 < 173206/100000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have e := mul_le_mul hk.le hm.le (Real.sqrt_nonneg _) (by norm_num)
  have c := sin_sq_eq_half_sub (π/24)
  rw [show 2*(π/24)=π/4-π/6 by ring, cos_sub,cos_pi_div_four,
    sin_pi_div_four,cos_pi_div_six,sin_pi_div_six] at c
  have hx : 0 ≤ sin (π/72) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have e' := sin_three_mul (π/72)
  rw [show 3*(π/72)=π/24 by ring] at e'
  have h' : 3/23 < sin (π/24) := by
    by_contra! no
    have h₀ : 0 ≤ sin (π/24) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    nlinarith only [c,hk,e,mul_self_le_mul_self h₀ no]
  linarith only [e',h',pow_nonneg hx 3]

theorem polynomial (lo : 0 < u) (hi : u < 1) :
    23*u*(1-u)^2 < (1+u)*(141/100+1+u-u^2) := by
  have id : (1+u)*(141/100+1+u-u^2)-23*u*(1-u)^2 =
      (24*(1-u)+226/25)*(u-27/100)^2+3/2500*u+173/125000 := by ring
  apply sub_pos.mp
  rw [id]
  have e := sub_pos.mpr hi
  positivity

theorem loss (lo : 0 < u) (hi : u < 1)
    (ph : 0 ≤ h) (lb : 1+2*u-u^2 ≤ h^2) :
    23*u*(k-h) < 1+u := by
  have pk : 141/100 < k := by nlinarith [kk,k_pos]
  have g : 1+u-u^2 ≤ h := by
    have ex : 0 ≤ u^3*(2-u) := mul_nonneg (by positivity) (by linarith)
    have eq : (1+u-u^2)^2 = 1+2*u-u^2-u^3*(2-u) := by ring
    nlinarith only [eq,ex,ph,lb]
  have ex : (k-h)*(k+h) ≤ (1-u)^2 := by nlinarith only [lb,kk]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ k+h by linarith)
  rw [mul_assoc (23*u)]
  exact (mul_le_mul_of_nonneg_left ex (by positivity : 0 ≤ 23*u)).trans_lt
    ((polynomial lo hi).trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

/-- Comparison after clearing the denominators in the two sines. -/
theorem sin_loss (lo : 0 < u) (hi : u < 1)
    (pe : 0 ≤ η) (he : η ≤ π/2) (pt : 0 ≤ t) (ht : t ≤ π/2)
    (tilt : sin t = u*cos t) (radius : (1+u)*sin η ≤ k*u) :
    sin (η-t) < 1/23 := by
  have ce := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) he
  have ct := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) ht
  have se := sin_nonneg_of_nonneg_of_le_pi pe (by linarith [pi_pos])
  have squares := mul_self_le_mul_self (by positivity) radius
  have kk' : (k*u)^2 = 2*u^2 := by rw [mul_pow,kk]
  have sq' : (1+u)^2 * (sin η)^2 ≤ 2*u^2 := by
    rw [← mul_pow,← kk']
    simpa only [sq] using squares
  have lb : 1+2*u-u^2 ≤ ((1+u)*cos η)^2 := by
    have i : (1+u)^2 * (sin η)^2 + ((1+u)*cos η)^2 = (1+u)^2 := by
      rw [mul_pow (1+u) (cos η),← mul_add,sin_sq_add_cos_sq,mul_one]
    linarith
  have e := loss lo hi (show 0 ≤ (1+u)*cos η by positivity) lb
  rw [sin_sub,tilt]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 23*(1+u) by positivity)
  have h₂ : 23*(1+u)*sin η-23*u*((1+u)*cos η) <
      1+u := by linarith only [radius,e]
  rcases ct.eq_or_lt with eq|lt
  · rw [← eq]
    linarith
  have h₃ := mul_lt_mul_of_pos_right h₂ lt
  have h₄ := mul_le_mul_of_nonneg_left (cos_le_one t) (show 0 ≤ 1+u by positivity)
  linarith only [h₃,h₄]

theorem sector (lo : 0 < u) (hi : u < 1)
    (pe : 0 ≤ η) (he : η ≤ π/2) (pt : 0 ≤ t) (ht : t ≤ π/2)
    (tilt : sin t = u*cos t) (radius : (1+u)*sin η ≤ k*u) :
    107*π/72 < (5*π/2+t) - (π+max t η) := by
  have e := (sin_loss lo hi pe he pt ht tilt radius).trans sin_margin
  have lt : η-t < π/72 := by
    by_contra! ge
    exact not_le_of_gt e (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) (by linarith) ge)
  rw [max_def]
  split <;> linarith [pi_pos]

/-- Weakly increasing values read in cyclic order, allowing the cut
to occur anywhere between the four marks. -/
def Sorted (a b c d : ℝ) : Prop :=
  (a ≤ b ∧ b ≤ c ∧ c ≤ d) ∨ (b ≤ c ∧ c ≤ d ∧ d ≤ a) ∨
  (c ≤ d ∧ d ≤ a ∧ a ≤ b) ∨ (d ≤ a ∧ a ≤ b ∧ b ≤ c)

/-- If O is the origin and B has direction (g,f), these are the
vertical coordinates multiplied by √2. At phase zero the sum of
the two opposite increments is X*f. -/
theorem unsorted {a b c d f g : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (x : 0 < X a b c) (y : Y a c d = 0) (cone : |f| < g) :
    ¬ Sorted (a*(f-g)) (k*b*f) (c*(f+g)) (k*d*g) := by
  have pg := (abs_nonneg _).trans_lt cone
  have lt : a*(f-g) < k*d*g :=
    (mul_neg_of_pos_of_neg ha (sub_neg.mpr ((le_abs_self f).trans_lt cone))).trans
      (mul_pos (mul_pos k_pos hd) pg)
  intro sort
  obtain ⟨ab,cd⟩ : a*(f-g) ≤ k*b*f ∧ c*(f+g) ≤ k*d*g := by
    rcases sort with ⟨i,_,j⟩|⟨_,_,e⟩|⟨_,e,_⟩|⟨e,_,_⟩
    · exact ⟨i,j⟩
    all_goals exact False.elim (not_le_of_gt lt e)
  unfold Y at y
  have eq : (c-a-k*d)*g = 0 := by rw [y,zero_mul]
  have sum : 0 ≤ X a b c * f := by
    unfold X
    linear_combination ab + cd - eq
  have nf := nonneg_of_mul_nonneg_right sum x
  have loss : c*f+a*g ≤ 0 := by linear_combination cd - eq
  linarith only [loss,mul_nonneg hc.le nf,mul_pos ha pg]

theorem forward_cone {b r f g : ℝ}
    (pr : 0 < r) (far : k*r < b) (unit : f^2+g^2 = 1)
    (height : |b*f| ≤ r) (side : -r ≤ b*g) : |f| < g := by
  have pb := lt_trans (mul_pos k_pos pr) far
  have e : 2*r^2 < b^2 := by
    rw [← kk,← mul_pow]
    exact sq_lt_sq' (by linarith [mul_pos k_pos pr]) far
  have eq : (b*f)^2+(b*g)^2 = b^2 := by
    rw [mul_pow,mul_pow,← mul_add,unit,mul_one]
  have q : r < b*g := by
    by_contra! h
    have up := mul_self_le_mul_self (abs_nonneg _) height
    have down := mul_self_le_mul_self (abs_nonneg (b*g)) (abs_le.mpr ⟨side,h⟩)
    rw [abs_mul_abs_self] at up down
    nlinarith only [up,down,eq,e]
  apply lt_of_mul_lt_mul_left _ pb.le
  rw [abs_mul,abs_of_pos pb] at height
  exact height.trans_lt q


end SquarePeg.MedialFan
end
