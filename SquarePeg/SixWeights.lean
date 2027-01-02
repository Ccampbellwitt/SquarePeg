import SquarePeg.SixBalance

/-!
# Three centered chords with variable auxiliary lengths

Fix the middle squared direction at 1. The two remaining unit
directions are u and v. Positive numbers a and b are the ratios
of the first and last squared lengths to the middle one.
-/
noncomputable section
namespace SquarePeg.Six
open Complex AlignedIncidence

variable {u v : ℂ} {a b : ℝ}

structure Safe (u v : ℂ) (a b : ℝ) : Prop where
  first : 0 < a
  last : 0 < b
  one : u = -1 → a ≠ 1
  two : v = -1 → b ≠ 1
  three : u = -v → a ≠ b

def score (u v : ℂ) (a b : ℝ) : ℂ := ratio (a*u) (b*v)

private theorem pair {c d : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : 0 < c) (hd : 0 < d) (diff : u = -v → c ≠ d) :
    (c:ℂ)*u + (d:ℂ)*v ≠ 0 := by
  intro e
  have f := eq_neg_of_add_eq_zero_left e
  have k := congrArg norm f
  rw [norm_neg,norm_mul,norm_mul,hu,hv,norm_real,norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hc,abs_of_pos hd,mul_one,mul_one] at k
  apply diff _ k
  rw [← k,← mul_neg] at f
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr hc.ne') f

theorem Safe.den (h : Safe u v a b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (a:ℂ)*u + (b:ℂ)*v ≠ 0 :=
  pair hu hv h.first h.last h.three

theorem Safe.clear (h : Safe u v a b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    score u v a b ≠ 0 := by
  apply div_ne_zero _ (h.den hu hv)
  apply mul_ne_zero
  · simpa using pair hu (norm_one : ‖(1:ℂ)‖ = 1) h.first one_pos h.one
  simpa using pair hv (norm_one : ‖(1:ℂ)‖ = 1) h.last one_pos h.two

theorem Safe.face (h : Safe u v a b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (edge : (u = 1 ∧ a = 1) ∨ (v = 1 ∧ b = 1)) :
    bearing (score u v a b) = 1 := by
  have e : score u v a b = 2 := by
    apply (div_eq_iff (h.den hu hv)).mpr
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> push_cast <;> ring
  rw [e]
  simp [bearing,Complex.arg_ofReal_of_nonneg]

theorem Safe.negative (h : Safe u v a b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hit : bearing (score u v a b) = Circle.exp Real.pi) :
    Balanced u v ∧ ¬ ((a < 1 ∧ 1 < b) ∨ (1 < a ∧ b < 1)) := by
  obtain ⟨k,n⟩ := negative_of_phase (x := (a:ℂ)*u) (y := (b:ℂ)*v)
    (h.clear hu hv) hit
  constructor
  · intro w hw hwu hwv
    apply n.balanced w hw
    · rw [mul_left_comm,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_pos h.first hwu
    rw [mul_left_comm,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_pos h.last hwv
  have s := n.sign
  have p := normSq_pos.mpr n.clear
  have q := n.pos
  rw [normSq_mul,normSq_mul,normSq_ofReal,normSq_ofReal,normSq_eq_norm_sq u,
    normSq_eq_norm_sq v,hu,hv] at s
  simp only [one_pow,mul_one] at s
  rintro (⟨l,r⟩|⟨l,r⟩)
  · have left := mul_pos p (show 0 < b*b-1 by nlinarith)
    have right := mul_neg_of_pos_of_neg q (show a*a-1 < 0 by nlinarith [h.first])
    nlinarith only [s,left,right]
  have left := mul_neg_of_pos_of_neg p (show b*b-1 < 0 by nlinarith [h.last])
  have right := mul_pos q (show 0 < a*a-1 by nlinarith)
  nlinarith only [s,left,right]

end SquarePeg.Six
