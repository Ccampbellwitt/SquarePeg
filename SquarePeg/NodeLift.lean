import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Double-cover algebra at an unordered pair

Use the two root values relative to a puncture. A choice of a square
root of the product splits the discriminant into two factors. With
the boundary sign fixed, only one factor has zero boundary degree.
-/
noncomputable section
namespace SquarePeg.PegScale.NodeLift

def plus (u v c : ℂ) := u + v + 2*c

theorem factor {u v c : ℂ} (hc : c^2 = u*v) :
    plus u v c * plus u v (-c) = (u-v)^2 := by
  unfold plus
  linear_combination -4 * hc

theorem odd {u v c : ℂ} (hc : c^2 = u*v) :
    plus u v c = 0 ↔ u = v ∧ c = -u := by
  constructor
  · intro h
    have e := factor hc
    rw [h,zero_mul] at e
    have hv := sub_eq_zero.mp (pow_eq_zero e.symm)
    refine ⟨hv,?_⟩
    rw [←hv] at h
    unfold plus at h
    linear_combination h / 2
  · rintro ⟨rfl,rfl⟩
    unfold plus
    ring

theorem complementary_ne {u v c : ℂ} (hc : c^2 = u*v) (hu : u ≠ 0)
    (h : plus u v c = 0) : plus u v (-c) ≠ 0 := by
  obtain ⟨rfl,rfl⟩ := (odd hc).mp h
  unfold plus
  have hh : u + u + 2 * - -u = 4*u := by ring
  rw [hh]
  exact mul_ne_zero (by norm_num) hu

def root (u c b : ℂ) := (u+c)/b

theorem lift_pair {u v c b : ℂ} (hc : c^2 = u*v)
    (hb : b^2 = plus u v c) (h : b ≠ 0) :
    (root u c b)^2 = u ∧ (root v c b)^2 = v ∧
    root u c b + root v c b = b ∧ root u c b * root v c b = c := by
  unfold root
  unfold plus at hb
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  · linear_combination hc - u * hb
  · linear_combination hc - v * hb
  · linear_combination -hb
  · linear_combination -hc - c * hb

theorem diagonal {u b : ℂ} (hb : b^2 = u) (hn : b ≠ 0) :
    root u u (2*b) = b := by
  unfold root
  field_simp
  linear_combination -2 * hb

theorem no_odd_zeros {ι : Type} (s : Finset ι) (degree : ι → ℤ)
    (zero : ∑ i ∈ s, degree i = 0)
    (positive : ∀ i ∈ s, 0 < degree i) : s = ∅ := by
  by_contra h
  have p := Finset.sum_pos positive (Finset.nonempty_iff_ne_empty.mpr h)
  exact p.ne' zero

end SquarePeg.PegScale.NodeLift
