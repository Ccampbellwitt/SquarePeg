import SquarePeg.HalfPlaneCrossing

/-! Alternating boundary returns force an intersection in the closed half-plane. -/
namespace SquarePeg.Tip
open scoped unitInterval

/-- The quotient normalizes the final face to a constant, using only
disjointness of the first path from the last point of the second. -/
theorem returns {P Q : I → ℂ} (cp : Continuous P) (cq : Continuous Q)
    (p : ∀ x, 0 ≤ (P x).re) (q : ∀ x, 0 ≤ (Q x).re)
    (p0 : (P 0).re=0) (p1 : (P 1).re=0) (q0 : (Q 0).re=0) (q1 : (Q 1).re=0)
    (l : (P 0).im < (Q 0).im) (m : (Q 0).im < (P 1).im) (r : (P 1).im < (Q 1).im) :
    ∃ x y, P x = Q y := by
  by_contra! miss
  have nz (x : I) : P x - Q 1 ≠ 0 := sub_ne_zero.mpr (miss x 1)
  let v := fun z : I × I => -Complex.I * ((P z.1 - Q z.2) / (P z.1 - Q 1))
  have cv : Continuous v := continuous_const.mul (((cp.comp continuous_fst).sub
    (cq.comp continuous_snd)).div ((cp.comp continuous_fst).sub continuous_const)
      (fun z => nz z.1))
  have start (x : I) : 0 ≤ (v (x,0)).re := by
    simp [v,Complex.div_im,q0,q1]
    rw [← sub_nonneg, ← sub_div,show ((P x).im - (Q 0).im) * (P x).re -
      (P x).re * ((P x).im - (Q 1).im) = ((Q 1).im - (Q 0).im) * (P x).re by ring]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (m.trans r).le) (p x))
      (Complex.normSq_nonneg _)
  have finish (x : I) : (v (x,1)).re ≤ 0 := by simp [v,div_self (nz x)]
  have side (x : I) (hx : (P x).re = 0) (lt : (P x).im < (Q 1).im) (t : I) :
      (v (x,t)).re ≤ 0 := by
    simp [v,Complex.div_im,hx,q1]
    rw [neg_div,neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (q t) (sub_nonpos.mpr lt.le)) (Complex.normSq_nonneg _)
  have hi : 0 < (v (1,0)).im := by
    simp [v,Complex.div_re,p1,q0,q1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr m) (sub_neg.mpr r))
      (Complex.normSq_pos.mpr (nz 1))
  have lo : (v (0,0)).im < 0 := by
    simp [v,Complex.div_re,p0,q0,q1]
    exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr l) (sub_neg.mpr (l.trans (m.trans r))))
      (Complex.normSq_pos.mpr (nz 0))
  obtain ⟨x,y,e⟩ := HalfPlaneCrossing.moving_zero cv start finish
    (side 1 p1 r) hi (side 0 p0 (l.trans (m.trans r))) lo
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (div_ne_zero (sub_ne_zero.mpr (miss x y)) (nz x)) e

end SquarePeg.Tip
