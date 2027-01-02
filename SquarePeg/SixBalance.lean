import SquarePeg.SixPassage
import Mathlib.Tactic.LinearCombination

/-!
# A negative real phase forces balance

Normalize the squared complex direction of the middle chord to one.
A negative real quotient gives a positive dependence of the three
directions and prevents the three lengths from being strictly monotone.
-/
noncomputable section
namespace SquarePeg.Six
open Complex AlignedIncidence
open scoped ComplexConjugate

def ratio (x y : ℂ) : ℂ := (x+1)*(y+1)/(x+y)

def Balanced (x y : ℂ) : Prop :=
  ∀ v : ℂ, 0 < v.re → 0 < (v*x).re → 0 < (v*y).re → False

variable {x y : ℂ} {k : ℝ}

structure Negative (x y : ℂ) (k : ℝ) : Prop where
  high : 1 < k
  eq : (x+k)*y = -(k*x+1)

theorem negative_of_phase (hn : ratio x y ≠ 0)
    (h : bearing (ratio x y) = Circle.exp Real.pi) : ∃ k, Negative x y k := by
  have neg : ratio x y = -(‖ratio x y‖ : ℂ) := by
    have e : (‖ratio x y‖ : ℂ) * (bearing (ratio x y) : ℂ) = ratio x y :=
      Complex.norm_mul_exp_arg_mul_I _
    rw [h] at e
    simpa [Circle.coe_exp,Complex.exp_pi_mul_I] using e.symm
  have d : x+y ≠ 0 := fun e => hn (by simp [ratio,e])
  have e := (div_eq_iff d).mp neg
  refine ⟨1+‖ratio x y‖,by linarith [norm_pos_iff.mpr hn],?_⟩
  push_cast
  linear_combination e

theorem Negative.clear (h : Negative x y k) : x + k ≠ 0 := by
  intro no
  have e := h.eq
  rw [no,zero_mul,eq_neg_iff_add_eq_zero,zero_add] at e
  have t : (k : ℂ)^2 = 1 := by linear_combination (k : ℂ) * no - e
  have t' : k^2 = 1 := by exact_mod_cast t
  nlinarith [h.high]

theorem Negative.sign (h : Negative x y k) :
    normSq (x+k) * (normSq y - 1) = (k^2-1)*(normSq x-1) := by
  have p := congrArg normSq h.eq
  rw [normSq_mul,normSq_neg] at p
  rw [mul_sub,mul_one,p,normSq_add,normSq_add,normSq_mul]
  simp
  ring

theorem Negative.mix (h : Negative x y k) :
    ((k^2-1:ℝ):ℂ)*x + ((k*(normSq x+1)+2*x.re:ℝ):ℂ) +
      (normSq (x+k):ℂ)*y = 0 := by
  rw [normSq_eq_conj_mul_self,ofReal_add,← add_conj]
  push_cast
  rw [normSq_eq_conj_mul_self,map_add,conj_ofReal]
  linear_combination (conj x + (k:ℂ)) * h.eq

theorem Negative.pos (h : Negative x y k) : 0 < k^2-1 := by
  nlinarith [h.high]

theorem Negative.balanced (h : Negative x y k) : Balanced x y := by
  have p : 0 < k*(normSq x+1)+2*x.re := by
    nlinarith [mul_pos (sub_pos.mpr h.high) (show 0 < normSq x+1 by
      linarith [normSq_nonneg x]), re_sq_le_normSq x, sq_nonneg (x.re+1)]
  intro v hv hx hy
  have t := congrArg (fun w : ℂ => (v*w).re) h.mix
  simp only [mul_add,mul_zero,zero_re,mul_re,ofReal_re,ofReal_im,mul_im,
    mul_zero,zero_mul,sub_zero,zero_add,add_zero,add_re] at t
  rw [mul_re] at hx hy
  nlinarith only [t,mul_pos p hv,mul_pos h.pos hx,mul_pos (normSq_pos.mpr h.clear) hy]

end SquarePeg.Six
