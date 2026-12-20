import SquarePeg.TransportMeasure

/-! Opposite orders on two reversed arcs preclude the same weak interior side. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

variable {x y : I → ℝ}

structure Reverse (γ : ℝ → ℂ) (x y : I → ℝ) (d : ℝ) : Prop where
  cx : Continuous x
  cy : Continuous y
  xm : ∀ t, x t ∈ Ioo d (d+1)
  ym : ∀ t, y t ∈ Ioo d (d+1)
  up : x 0 < x 1
  down : y 1 < y 0
  origin : γ d = 0
  start : Complex.I * γ (x 0) = γ (y 1)
  finish : Complex.I * γ (x 1) = γ (y 0)
  apart : ∀ t, Complex.I * γ (x t) ≠ γ (y t)

namespace Reverse
variable (q : Reverse γ x y d)
include q

theorem other (t) : -Complex.I * γ (y t) ≠ γ (x t) := by
  apply sub_ne_zero.mp
  rw [aligned]
  exact mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (q.apart t))

theorem back : -Complex.I * γ (y 0) = γ (x 1) ∧ -Complex.I * γ (y 1) = γ (x 0) := by
  rw [← q.finish,← q.start]
  simp only [← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,and_self]

theorem gaps (h : Calibrated a) :
    gap a.k (γ (x 0)) (γ (x 1)) = x 1 - x 0 ∧
    gap a.k (γ (y 1)) (γ (y 0)) = y 0 - y 1 :=
  ⟨h.forward (sub_pos.mpr q.up) (by linarith [(q.xm 0).1,(q.xm 1).2]),
    h.forward (sub_pos.mpr q.down) (by linarith [(q.ym 1).1,(q.ym 0).2])⟩

theorem no_inside (h : Calibrated a)
    (f : ∀ t, 0 ≤ a.ρ (Complex.I * γ (x t)))
    (g : ∀ t, 0 ≤ a.ρ (-Complex.I * γ (y t))) : False := by
  have e := (measure_in h q.cx q.cy q.apart f).equal
    (measure_in h q.cy q.cx q.other g) Complex.I_ne_zero (fun _ => aligned)
    (fun t => sub_ne_zero.mpr (q.apart t))
  have l (t) (v : Complex.I * γ (x t) ∈ range γ) :=
    a.agree _ (mem_range_self _) _ v (q.apart t).symm
  have r (t) (v : -Complex.I * γ (y t) ∈ range γ) :=
    a.agree _ (mem_range_self _) _ v (q.other t).symm
  unfold innerTurn at e
  rw [l 0 (q.start.symm ▸ mem_range_self _),l 1 (q.finish.symm ▸ mem_range_self _),
    r 0 (q.back.1.symm ▸ mem_range_self _),r 1 (q.back.2.symm ▸ mem_range_self _),
    q.start,q.finish,q.back.1,q.back.2] at e
  obtain ⟨u,v⟩ := q.gaps h
  unfold gap at u v
  linarith

end Reverse

end SquarePeg.Transport
