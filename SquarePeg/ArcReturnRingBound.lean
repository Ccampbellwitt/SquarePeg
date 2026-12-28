import SquarePeg.ArcReturnHullTest

/-! An interior point on a chord forces a distant corner.  The final
strict inequality comes from extending its ray to the boundary. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O Q : ℂ} {r : ℝ}

theorem through_pythagoras {p : PairSpace} (h : Through γ O p) :
    ‖O - third (γ p.1) (γ p.2)‖^2 = ‖O - γ p.1‖^2 + (chord γ p)^2 := by
  obtain ⟨a,_,e⟩ := h
  have d : γ p.2 - γ p.1 = (a:ℂ)*(O-γ p.1) := by rw [e]; ring
  rw [chord,dist_comm,dist_eq_norm,third,d]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem farther_boundary (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (q : 0 < ρ Q) (ne : O ≠ Q) :
    ∃ w, ‖O - Q‖ < ‖O - γ w‖ := by
  obtain ⟨w,eq⟩ := direction_hit c pos bd q (Circle.exp π * bearing (Q-O))
  have n : Q ≠ γ w := fun e => q.ne' ((bd _).mpr ⟨_,e.symm⟩)
  obtain ⟨a,ha,e⟩ := beyond ne.symm n ((div_eq_iff_eq_mul).mpr eq)
  refine ⟨w,?_⟩
  rw [norm_sub_rev O Q,norm_sub_rev O (γ w),e,add_sub_cancel_left,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < a by linarith)]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)) ha

theorem square_of_ring (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) → Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) (rp : 0 < r) (clear : ∀ z, r ≤ ‖O - γ z‖)
    (cap : ∀ z, ‖O - γ z‖^2 ≤ 5*r^2) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨p,h,i⟩ := through_inward c inj cr pos bd miss (wrap miss) o
  let Y := third (γ p.1) (γ p.2)
  have l : 2*r ≤ chord γ p := by
    rw [through_length h]
    linarith [clear p.1,clear p.2]
  have big : 5*r^2 ≤ ‖O-Y‖^2 := by
    unfold Y
    rw [through_pythagoras h]
    nlinarith [pow_le_pow_left₀ rp.le (clear p.1) 2,
      pow_le_pow_left₀ (show 0 ≤ 2*r by linarith) l 2]
  have ne : O ≠ Y := by
    intro eq
    rw [eq,sub_self,norm_zero] at big
    nlinarith [sq_pos_of_pos rp]
  obtain ⟨w,gt⟩ := farther_boundary c pos bd i.1 ne
  exact (not_le.mpr (pow_lt_pow_left₀ gt (norm_nonneg _) (by decide : 2 ≠ 0)))
    ((cap w).trans big)

end SquarePeg.ArcReturn
