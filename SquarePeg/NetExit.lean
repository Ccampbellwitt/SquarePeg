import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

namespace SquarePeg.NetExit

/-- An infeasible opposite split forces large ratios on both low-high edges.
The squared radii are normalized by half the common opposite sum. -/
theorem wall_jumps (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 1 < x^2 + y^2) :
    2*(1-y) < 1+x ∧ 2*(1-x) < 1+y := by
  have hsum : 1 < x+y := by
    by_contra! hle
    nlinarith [mul_nonneg hx hy, mul_self_le_mul_self (by linarith : 0 ≤ x+y) hle]
  constructor <;> linarith

/-- Removing two exit neighborhoods leaves a long connected interval.
Here p and q are the ordered endpoint lifts in [0,h]. -/
theorem exit_interval (p q h d : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ h) (hd : 0 < d) (hh : 4*d < h) :
    ∃ l r : ℝ, 0 ≤ l ∧ r ≤ h ∧ l < r ∧ h-4*d ≤ 3*(r-l) ∧
      ∀ x : ℝ, l ≤ x → x ≤ r → d ≤ |p-x| ∧ d ≤ |q-x| := by
  by_cases a : h-4*d ≤ 3*(p-d)
  · refine ⟨0,p-d,le_rfl,by linarith,by linarith,by linarith,?_⟩
    intro x _ hx
    constructor <;> apply le_abs.mpr <;> left <;> linarith
  by_cases b : h-4*d ≤ 3*(h-q-d)
  · refine ⟨q+d,h,by linarith,le_rfl,by linarith,by linarith,?_⟩
    intro x hx _
    constructor <;> apply le_abs.mpr <;> right <;> linarith
  · refine ⟨p+d,q-d,by linarith,by linarith,by linarith,by linarith,?_⟩
    intro x hx hy
    exact ⟨le_abs.mpr (Or.inr (by linarith)), le_abs.mpr (Or.inl (by linarith))⟩

/-- At most two occupied-label changes per grid cell.
Select an entire block whose internal cuts avoid every change. -/
theorem stable_block (cells : Finset ℕ) (lo hi : ℕ → ℕ) (m : ℕ) :
    ∃ j < 2*cells.card + 1, ∀ c ∈ cells, ∀ x : ℕ,
      j*m ≤ x → x < (j+1)*m →
      (lo c ≤ x ∧ x < hi c ↔ lo c ≤ j*m ∧ j*m < hi c) := by
  let bad := (cells.image (fun c => lo c / m)) ∪ (cells.image (fun c => hi c / m))
  have hc : bad.card < (Finset.range (2*cells.card+1)).card := by
    rw [Finset.card_range]
    have h := Finset.card_union_le (cells.image (fun c => lo c / m))
      (cells.image (fun c => hi c / m))
    have h₁ := Finset.card_image_le (s := cells) (f := fun c => lo c / m)
    have h₂ := Finset.card_image_le (s := cells) (f := fun c => hi c / m)
    unfold bad
    omega
  obtain ⟨j,hj,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  intro c hc x hx hy
  have hm : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hy
  have aux (t : ℕ) (hne : t / m ≠ j) : t ≤ x ↔ t ≤ j*m := by
    constructor
    · intro h
      by_contra! hl
      exact hne (Nat.div_eq_of_lt_le (by omega) (by omega))
    · exact fun h => le_trans h hx
  have a := aux (lo c) (fun h => hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,hc,h⟩)))
  have b := aux (hi c) (fun h => hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,hc,h⟩)))
  omega

end SquarePeg.NetExit
