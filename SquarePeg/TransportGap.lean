import SquarePeg.TransportScore

/-! The gap formula fixes the integer jump, even at a tangency. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

theorem difference (h : Calibrated a) (mz : z ∈ Ioo d (d+1))
    {x : I} {y : ℝ} (m : y ∈ Ioo d (d+1)) (b : W x = γ y) (n : W x ≠ γ z) :
    (inside a W d z x - outside a W d z x = 1 ∧ y < z) ∨
    (inside a W d z x - outside a W d z x = 0 ∧ z < y) := by
  obtain ⟨p,q⟩ := mz
  obtain ⟨r,s⟩ := m
  have k : γ z ≠ γ y := by rw [← b]; exact Ne.symm n
  have f : 0 < y-d := by linarith
  have g : y-d < 1 := by linarith
  have e : inside a W d z x - outside a W d z x =
      gap a.k (γ z) (γ y) - gap a.k (γ d) (γ y) + (z-d) := by
    rw [inside,outside,b,a.agree _ (mem_range_self _) _ (mem_range_self _) k,
      a.agree _ (mem_range_self _) _ (mem_range_self _) (h.ne f g)]
    unfold gap
    ring
  rw [e,h.forward f g]
  rcases lt_or_gt_of_ne (show y ≠ z by rintro rfl; exact k rfl) with v|v
  · left
    rw [h.reverse (u := y) (v := z) (by linarith) (by linarith)]
    exact ⟨by ring,v⟩
  right
  rw [h.forward (u := z) (v := y) (by linarith) (by linarith)]
  exact ⟨by ring,v⟩

theorem integer_shift {u v : ℝ} (e : Circle.exp (2*π*u) = Circle.exp v) :
    ∃ j : ℤ, u - v/(2*π) = j := by
  obtain ⟨j,f⟩ := Circle.exp_eq_exp.mp e
  refine ⟨j,?_⟩
  apply mul_left_cancel₀ two_pi_pos.ne'
  rw [mul_sub,mul_div_cancel₀ _ two_pi_pos.ne']
  linarith

theorem discrete {s : Set I} {f : I → ℝ} (c : ContinuousOn f s)
    (m : ∀ x ∈ s, ∃ j : ℤ, f x = j) :
    ContinuousOn (fun x => near (f x)) s := by
  apply near_cont c (δ := 1/4) (by norm_num)
  intro x hx
  obtain ⟨j,e⟩ := m x hx
  exact ⟨j,by rw [e]; norm_num⟩

end SquarePeg.Transport
