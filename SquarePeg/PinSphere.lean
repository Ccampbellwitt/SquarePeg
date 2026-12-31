import SquarePeg.ChordSweep
import SquarePeg.MedialContact

/-! Boundary and seam checks for the two pin disks and their
joining cylinder. All tests use the same pole and the same A. -/
noncomputable section
namespace SquarePeg.PinSphere
open Set AcutePin ChordSweep CenterRays

variable {ε m : ℝ} {T O B A H : ℂ} {s t : ℝ}

/-- The base disk cut in physical A coordinates, with terminal
point translated to zero. On the cylinder we need no nearest
hypothesis. At the seams either alternative suffices. -/
structure Chart (B A O : ℂ) (m ε : ℝ) : Prop where
  small : 3*m < ε
  pole : ‖B‖ ≤ m
  endPt : ‖O‖ ≤ m
  size : ‖A‖ ≤ ε
  face : ‖A‖ = ε ∨ ‖O-B‖ ≤ ‖O-A‖

theorem upper (c : Chart B A O m ε) : ‖A-B‖ ≤ ε+m :=
  (norm_sub_le A B).trans (add_le_add c.size c.pole)

theorem lower_rim (c : Chart B A O m ε) (rim : ‖A‖ = ε) :
    ‖O-B‖ < ‖A-B‖ := by
  linarith [norm_sub_le O B,c.pole,c.endPt,c.small,show ‖A‖ ≤ ‖A-B‖ + ‖B‖ by
    simpa only [sub_add_cancel] using norm_add_le (A-B) B]

theorem last (c : Chart B A O m ε) (off : O ≠ B)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    O ≠ center B A s t := by
  rcases c.face with e|p
  · intro h
    exact not_le.mpr (lower_rim c e) (bounds hs ht h).1
  exact pin_clear hs ht p off

theorem first (c : Chart B A O m ε) (far : 5*ε < ‖T‖)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    T ≠ center B A s t := by
  intro h
  have k2 : k ≤ 2 := by nlinarith [kk]
  have z := (bounds hs ht h).2.1.trans
    (mul_le_mul_of_nonneg_right k2 (norm_nonneg _))
  have w : ‖T‖ ≤ ‖T-B‖ + ‖B‖ := by
    simpa only [sub_add_cancel] using norm_add_le (T-B) B
  linarith [upper c,c.pole,c.small,norm_nonneg B]

theorem no_collapse (off : H ≠ B) (h : H = center B A s t) : A ≠ B := by
  rintro rfl
  apply off
  simpa only [ChordSweep.center,sub_self,mul_zero,add_zero] using h

theorem times (ρ : ℂ → ℝ) (hi : 0 < ρ H)
    (a : ρ A ≤ 0) (d : ρ (dia B A) ≤ 0)
    (ht : t ∈ Icc (0:ℝ) 1) (h : H = center B A s t) : t ∈ Ioo (0:ℝ) 1 := by
  constructor
  · refine ht.1.lt_of_ne ?_
    rintro rfl
    rw [h,ends.1] at hi
    exact not_lt.mpr d hi
  refine ht.2.lt_of_ne ?_
  rintro rfl
  rw [h,ends.2] at hi
  exact not_lt.mpr a hi

/-- Coordinates on a closed spherical lune via the L¹ norm.
The parameter triangle on each half is linear. -/
def Lune (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a+b+|c| = 1

def Diamond (x y : ℝ) : Prop := |x|+|y| ≤ 1

theorem param (x y : ℝ) :
    Lune ((1-|y|+x)/2) ((1-|y|-x)/2) y ↔ Diamond x y := by
  unfold Lune Diamond
  constructor
  · rintro ⟨a,b,_⟩
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      linarith
    rw [abs_of_nonpos h]
    linarith
  intro h
  exact ⟨by linarith [neg_le_abs x],by linarith [le_abs_self x],by ring⟩

theorem coordinates {a b c : ℝ} (h : Lune a b c) :
    Diamond (a-b) c ∧ (1-|c|+(a-b))/2 = a ∧ (1-|c|-(a-b))/2 = b := by
  have e : (1-|c|+(a-b))/2 = a := by linarith [h.2.2]
  have f : (1-|c|-(a-b))/2 = b := by linarith [h.2.2]
  refine ⟨(param _ _).mp ?_,e,f⟩
  rwa [e,f]

variable {ρ : ℂ → ℝ} {a b c r : ℝ}

structure Hit (ρ : ℂ → ℝ) (B A : ℂ) (r a b c : ℝ) : Prop where
  dir : Lune a b c
  pos : 0 < r
  pa : ρ A = -r*a
  pd : ρ (dia B A) = -r*k*b
  pc : ρ (adj B A) = -r*c

theorem sides (h : Hit ρ B A r a b c) :
    ρ A ≤ 0 ∧ ρ (dia B A) ≤ 0 := by
  rw [h.pa,h.pd]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.pos.le) h.dir.1,
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.pos.le) k_pos.le) h.dir.2.1⟩

theorem sum (h : Hit ρ B A r a b c) :
    r = -ρ A - ρ (dia B A)/k + |ρ (adj B A)| := by
  have z : -r*k*b/k = -r*b := by
    rw [div_eq_iff k_pos.ne']
    ring
  rw [h.pa,h.pd,h.pc,z,abs_mul,abs_neg,abs_of_pos h.pos]
  linear_combination -r*h.dir.2.2

theorem vertical {G : Set ℂ} (h : Hit ρ B A r 0 0 c)
    (z : ∀ X, ρ X = 0 ↔ X ∈ G) (hb : B ∈ G) (ne : A ≠ B) :
    A ∈ G ∧ B ∈ G ∧ dia B A ∈ G ∧ A ≠ B ∧
      ((c = 1 ∧ ρ (adj B A) < 0) ∨ (c = -1 ∧ 0 < ρ (adj B A))) := by
  refine ⟨(z _).mp (by rw [h.pa,mul_zero]),hb,
    (z _).mp (by rw [h.pd,mul_zero]),ne,?_⟩
  have a' := h.dir.2.2
  rw [h.pc]
  rcases le_total 0 c with m|m
  · rw [abs_of_nonneg m] at a'
    left
    have ec : c = 1 := by linarith
    exact ⟨ec,by rw [ec,mul_one]; exact neg_neg_of_pos h.pos⟩
  rw [abs_of_nonpos m] at a'
  right
  have ec : c = -1 := by linarith
  exact ⟨ec,by rw [ec,mul_neg_one,neg_neg]; exact h.pos⟩

theorem chord_bound (h : Hit ρ B A r a b c)
    (lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖) (ht : t ∈ Icc (0:ℝ) 1)
    (matchH : H = center B A 1 t) :
    2*ρ H + r*(a+k*b) ≤ ‖A-B‖ := by
  have f := offset ρ lip ht matchH
  rw [h.pa,h.pd] at f
  linarith

end SquarePeg.PinSphere
end
