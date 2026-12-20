import SquarePeg.TransportReverse

/-! Opposite orders preclude the same weak exterior side, including arbitrarily deep returns. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

variable {x y : I → ℝ}

namespace Reverse
variable (q : Reverse γ x y d)
include q

theorem no_outside (h : Calibrated a)
    (f : ∀ t, a.ρ (Complex.I * γ (x t)) ≤ 0)
    (g : ∀ t, a.ρ (-Complex.I * γ (y t)) ≤ 0) : False := by
  have p (t : ℝ) (m : t ∈ Ioo d (d+1)) : γ t ≠ 0 := by
    rw [← q.origin]
    exact (h.ne (sub_pos.mpr m.1) (by linarith [m.2])).symm
  have e := (measure_out h q.cx q.cy q.apart f q.origin
    (fun t => p _ (q.xm t)) Complex.I_ne_zero).equal
    (measure_out h q.cy q.cx q.other g q.origin
      (fun t => p _ (q.ym t)) (neg_ne_zero.mpr Complex.I_ne_zero))
    Complex.I_ne_zero (fun _ => aligned) (fun t => sub_ne_zero.mpr (q.apart t))
  unfold outerTurn at e
  rw [q.start,q.finish,q.back.1,q.back.2] at e
  have k (t : ℝ) (m : t ∈ Ioo d (d+1)) : gap a.k (γ d) (γ t) = t-d :=
    h.forward (sub_pos.mpr m.1) (by linarith [m.2])
  obtain ⟨u,v⟩ := q.gaps h
  unfold gap at u v k
  linarith only [e,u,v,k _ (q.xm 0),k _ (q.xm 1),k _ (q.ym 0),k _ (q.ym 1)]

end Reverse

end SquarePeg.Transport
