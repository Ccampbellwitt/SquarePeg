import Mathlib

/-! Algebraic interfaces for each cyclic choice of genuine pair.
The ordinary degree, geometric cuts and continuations are paper inputs. -/
namespace SquarePeg.SymmetricGap
open Complex

/-- U=A,T=B,V=C. -/
theorem first_residual (A B C : ℂ) :
    B-A-(-I)*(C-A) = I*(C-A-I*(B-A)) := by
  linear_combination (B-A)*Complex.I_mul_I

/-- U=B,T=C,V=A. -/
theorem last_residual (A B C : ℂ) :
    C-B-(1-I)*(A-B) = C-A-I*(B-A) := by ring

/-- U=C,T=A,V=B (the real acute diagonal chart). -/
theorem middle_residual (A B C : ℂ) :
    A-C-((1-I)/2)*(B-C) = -((1+I)/2)*(C-A-I*(B-A)) := by
  linear_combination ((A-B)/2)*Complex.I_mul_I

/-- No inserted third-parameter collision for a genuine chord
and a target avoiding both offset endpoints. -/
theorem distinct_third {U V T c : ℂ} (hv : V ≠ U) (hc0 : c ≠ 0)
    (hc1 : c ≠ 1) (h : T-U=c*(V-U)) : T ≠ U ∧ T ≠ V := by
  constructor
  · intro e
    rw [e,sub_self] at h
    exact (mul_ne_zero hc0 (sub_ne_zero.mpr hv)) h.symm
  · intro e
    have z : (c-1)*(V-U)=0 := by
      calc
        (c-1)*(V-U) = c*(V-U)-(V-U) := by ring
        _ = 0 := by rw [← h,e,sub_self]
    exact (mul_ne_zero (sub_ne_zero.mpr hc1) (sub_ne_zero.mpr hv)) z

theorem ratio_equiv {U V T c : ℂ} (hv : V ≠ U) :
    T-U-c*(V-U)=0 ↔ (T-U)/(V-U)=c := by
  rw [sub_eq_zero,div_eq_iff (sub_ne_zero.mpr hv)]

/-- The three rational readouts have product -1. -/
theorem turn_product {F : ℂ} (h0 : F ≠ 0) (h1 : F ≠ 1) :
    (1/F)*(F/(F-1))*(1-F)= -1 := by
  have h2 : F-1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp [h0,h2] <;> ring

theorem leg_norms {A B C : ℂ} (h : C-A=I*(B-A)) :
    ‖C-A‖=‖B-A‖ := by
  rw [h,norm_mul,Complex.norm_I,one_mul]

/-- The diagonal gap size is a positive constant times the leg size. -/
theorem diagonal_norm_factor {A B C : ℂ} (h : C-A=I*(B-A)) :
    ‖C-B‖=‖I-1‖*‖B-A‖ := by
  have e : C-B=(I-1)*(B-A) := by
    calc
      C-B = (C-A)-(B-A) := by ring
      _ = (I-1)*(B-A) := by rw [h]; ring
  rw [e,norm_mul]

theorem positive_diagonal_factor : 0 < ‖(I:ℂ)-1‖ := by
  apply norm_pos_iff.mpr
  intro e
  have h := congrArg Complex.im e
  norm_num at h

/-- Mod-two prefix weights count the two strict bracketing orders. -/
theorem bracket_parity {a b : ℤ} :
    (a*(1-b)+b*(1-a))%2=(a+b)%2 := by
  have e : a*(1-b)+b*(1-a)=a+b-2*(a*b) := by ring
  rw [e]
  omega

end SquarePeg.SymmetricGap
