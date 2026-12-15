import Mathlib.Data.List.Basic

/-! Odd crossing parity forces an alternating subsequence of four letters. -/
namespace SquarePeg.Exchange

/-- Number of ordered index pairs i < j carrying a followed by its opposite. -/
def beforeOpposite (a : Bool) : List Bool → ℕ
  | [] => 0
  | b :: w => beforeOpposite a w + if b = a then w.count (!a) else 0

theorem beforeOpposite_sum (w : List Bool) :
    beforeOpposite true w + beforeOpposite false w = w.count true * w.count false := by
  induction w with
  | nil => simp [beforeOpposite]
  | cons b w ih =>
    cases b <;> simp [beforeOpposite, List.count_cons, Nat.mul_add, Nat.add_mul] <;> omega

private theorem has_pair (a : Bool) (w : List Bool) (hp : 0 < beforeOpposite a w) :
    [a, !a].Sublist w := by
  induction w with
  | nil => simp [beforeOpposite] at hp
  | cons b w ih =>
    by_cases h : 0 < beforeOpposite a w
    · exact (ih h).cons b
    by_cases he : b = a
    · subst b
      simp [beforeOpposite] at hp
      exact (List.singleton_sublist.mpr (List.count_pos_iff.mp
        (show 0 < w.count (!a) by omega))).cons₂ a
    simp [beforeOpposite, he] at hp
    omega

private theorem has_triple (a : Bool) (w : List Bool)
    (he : w.count (!a) % 2 = 0) (hp : beforeOpposite a w % 2 = 1) :
    [!a, a, !a].Sublist w := by
  induction w with
  | nil => simp [beforeOpposite] at hp
  | cons b w ih =>
    by_cases hb : b = a
    · subst b
      have h : (a == !a) = false := by cases a <;> decide
      simp [List.count_cons, h] at he
      simp [beforeOpposite] at hp
      exact (ih he (by omega)).cons a
    have h : b = !a := by cases a <;> cases b <;> simp_all
    simp [beforeOpposite, hb] at hp
    rw [h]
    exact (has_pair a w (by omega)).cons₂ (!a)

/-- Both letters have even multiplicity and the number of true-before-false
pairs is odd. Either orientation of the alternating subsequence is allowed. -/
theorem alternating_word (w : List Bool) (ht : w.count true % 2 = 0)
    (hf : w.count false % 2 = 0) (hp : beforeOpposite true w % 2 = 1) :
    [true,false,true,false].Sublist w ∨ [false,true,false,true].Sublist w := by
  have h : beforeOpposite false w % 2 = 1 := by
    have he : (beforeOpposite true w + beforeOpposite false w) % 2 = 0 := by
      rw [beforeOpposite_sum, Nat.mul_mod, ht]
      simp
    omega
  cases w with
  | nil => simp [beforeOpposite] at hp
  | cons b w =>
    cases b with
    | false =>
      simp [List.count_cons] at ht
      simp [beforeOpposite] at h
      exact Or.inr ((has_triple false w ht (by omega)).cons₂ false)
    | true =>
      simp [List.count_cons] at hf
      simp [beforeOpposite] at hp
      exact Or.inl ((has_triple true w hf (by omega)).cons₂ true)

end SquarePeg.Exchange
