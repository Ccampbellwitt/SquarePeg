import SquarePeg.PairedDepthsDoubleTurns
import SquarePeg.PairedDepthsIndex

/-!
# The outer index is zero or one

The local nonzero-index input would imply index one. Deriving a
nonzero index from a global Jordan curve is a separate question.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Real AlignedIncidence

variable {f g : ℝ → ℝ} {L s t : ℝ} {k : ℤ}

theorem outer_signs (hf : InCone f) (hg : InCone g) (L : ℝ) :
    AxisSigns (outerVector f g) L := by
  constructor
  · intro y hy
    simp only [outerVector,changes,coords_re,coords_im]
    refine ⟨far_positive hf hg hy.1 (hf.2 _ hy.1).1.le,?_⟩
    unfold rightChange
    linarith only [hg.1 0 le_rfl,hy.1,nonnegative_height hg (0-(f y+g 0))]
  intro y hy
  simp only [outerVector,changes,coords_re,coords_im]
  have e := far_positive hg hf hy.1 (hg.2 _ hy.1).1.le
  unfold leftChange rightChange at *
  rw [add_comm (g y) (f 0)] at e
  exact ⟨by linarith only [hf.1 0 le_rfl,hy.1,nonnegative_height hf (0-(f 0+g y))],
    by linarith only [e]⟩

theorem inner_signs (hf : InCone f) (hg : InCone g) (L : ℝ) :
    AxisSigns (innerVector f g) L := by
  constructor
  · intro y hy
    rw [inner_re,inner_im]
    unfold innerLeft outerLeft
    rw [hg.1 0 le_rfl,zero_add,zero_add,add_zero]
    exact ⟨by linarith only [(hf.2 _ hy.1).2,nonnegative_height hf (y+f y)],
      by linarith only [(hf.2 _ hy.1).2,(hg.2 _ (hf.2 _ hy.1).1).2]⟩
  intro y hy
  rw [inner_re,inner_im]
  unfold innerLeft outerLeft
  rw [hf.1 0 le_rfl,zero_add,zero_add,add_zero]
  exact ⟨by linarith only [(hg.2 _ hy.1).2,(hf.2 _ (hg.2 _ hy.1).1).2],
    by linarith only [(hg.2 _ hy.1).2,nonnegative_height hg (y+g y)]⟩

theorem outer_continuous (cf : Continuous f) (cg : Continuous g) :
    Continuous (Function.uncurry (outerVector f g)) := by
  unfold Function.uncurry outerVector changes
  apply coords_cont
  · unfold leftChange; fun_prop
  unfold rightChange; fun_prop

theorem inner_continuous (cf : Continuous f) (cg : Continuous g) :
    Continuous (Function.uncurry (innerVector f g)) := by
  unfold Function.uncurry innerVector changes
  apply coords_cont
  · unfold leftChange; fun_prop
  unfold rightChange; fun_prop

theorem vertical_coordinates {a b u : ℝ} (nz : coords a b ≠ 0)
    (eq : Circle.exp u = bearing (coords a b)) (c : cos u = 0) :
    a = 0 ∧ (sin u = -1 → b < 0) ∧ (sin u = 1 → 0 < b) := by
  have h := Exchange.radial (coords a b)
  rw [← eq,Circle.coe_exp] at h
  have l := congrArg Complex.re h
  have r := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,c,mul_zero,coords_re,coords_im] at l r
  have p := norm_pos_iff.mpr nz
  refine ⟨l.symm,?_,?_⟩
  · intro e
    rw [e] at r
    linarith
  intro e
  rw [e] at r
  linarith

theorem outer_index_bounds (w : IndexedLift (outerVector f g) L k)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g) (lp : 0 < L) :
    0 ≤ k ∧ k ≤ 1 := by
  have vert (p) (hp : p ∈ chart L) (u : ℝ) (eq : w.angle p = u) (c : cos u = 0) :=
    vertical_coordinates (a := leftChange f p.1 p.2 (f p.1+g p.2))
      (b := rightChange g p.1 p.2 (f p.1+g p.2))
      (w.nonzero _ hp) (u := u) (eq ▸ w.lift _ hp) c
  constructor
  · by_contra! neg
    have small : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    apply no_two_turns hf hg cf cg lp (φ := fun p => -w.angle p) w.continuous.neg
      (a := π/2) (b := -(π/2-2*π)) (by linarith only [pi_pos])
    · intro y hy
      linarith only [pi_pos,(w.vertical _ hy).1]
    · intro y hy
      linarith only [pi_pos,(w.horizontal _ hy).2,
        mul_le_mul_of_nonneg_right small (show 0 ≤ 2*π by positivity)]
    · intro p hp e
      have h := vert p hp (-(π/2)) (neg_eq_iff_eq_neg.mp e) (by simp)
      exact ⟨h.1,h.2.1 (by simp)⟩
    intro p hp e
    have h := vert p hp (π/2-2*π) (neg_injective e) (by rw [cos_sub_two_pi,cos_pi_div_two])
    exact ⟨h.1,h.2.2 (by rw [sin_sub_two_pi,sin_pi_div_two])⟩
  by_contra! high
  have big : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  apply no_two_turns hf hg cf cg lp w.continuous
    (a := -(π/2)+2*π) (b := π/2+2*π) (by linarith only [pi_pos])
  · intro y hy
    linarith only [pi_pos,(w.vertical _ hy).2]
  · intro y hy
    linarith only [pi_pos,(w.horizontal _ hy).1,
      mul_le_mul_of_nonneg_right big (show 0 ≤ 2*π by positivity)]
  · intro p hp e
    have h := vert p hp _ e (by rw [cos_add_two_pi,cos_neg,cos_pi_div_two])
    exact ⟨h.1,h.2.1 (by rw [sin_add_two_pi,sin_neg,sin_pi_div_two])⟩
  intro p hp e
  have h := vert p hp _ e (by rw [cos_add_two_pi,cos_pi_div_two])
  exact ⟨h.1,h.2.2 (by rw [sin_add_two_pi,sin_pi_div_two])⟩

theorem outer_index_one (w : IndexedLift (outerVector f g) L k)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (lp : 0 < L) (nonzero : k ≠ 0) : k = 1 := by
  obtain ⟨lo,hi⟩ := outer_index_bounds w hf hg cf cg lp
  exact exact_positive_count nonzero lo hi

theorem outer_dichotomy (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (lp : 0 < L)
    (nz : ∀ p ∈ chart L, outerVector f g p.1 p.2 ≠ 0) :
    Nonempty (IndexedLift (outerVector f g) L 0) ∨
      Nonempty (IndexedLift (outerVector f g) L 1) := by
  obtain ⟨k,⟨w⟩⟩ := indexed_lift (outer_continuous cf cg) nz lp (outer_signs hf hg L)
  by_cases zero : k = 0
  · subst k
    exact Or.inl ⟨w⟩
  have e := outer_index_one w hf hg cf cg lp zero
  subst k
  exact Or.inr ⟨w⟩

end SquarePeg.ArcReturn.PairedDepths
end
