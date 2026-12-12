import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquarePeg

/-- Last-hit face estimates for a hollow inner passage. The outer
band is narrowed using the lower bound l on inner squared radii. -/
theorem commonRoot_faces (a e p l H P m n d : ℝ)
    (he : 0 < e) (hP : P < p-2*e) (hp : p+2*e < H)
    (hm : a-e ≤ m) (hm' : m ≤ a+e)
    (hn : a-e ≤ n) (hn' : n ≤ a+e)
    (hd : 2*a-p ≤ d) :
    P+(2*a-p)-m-n < 0 ∧ 0 < H+d-m-n ∧
    0 < l+(2*a-l+3*e)-m-n := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem commonRoot_window (a e p s m n : ℝ)
    (hm : a-e ≤ m) (hm' : m ≤ a+e)
    (hn : a-e ≤ n) (hn' : n ≤ a+e)
    (hs : s+(2*a-p)-m-n = 0) :
    p-2*e ≤ s ∧ s ≤ p+2*e := by
  constructor <;> linarith

/-- Localized degree data. Each nonzero sign part must escape
through the last-hit face on every inner path. -/
theorem commonRoot_alternative {ι τ : Type} (a e : ℝ)
    (m n d : ι → τ → ℝ) (window : ι → τ → Prop)
    (bounds : ∀ i t, window i t →
      a-e ≤ m i t ∧ m i t ≤ a+e ∧ a-e ≤ n i t ∧ n i t ≤ a+e)
    (pos neg : ℤ) (total : pos+neg = 1)
    (exitPos : pos ≠ 0 → ∀ i, ∃ t, window i t ∧ n i t-m i t < 2*d i t)
    (exitNeg : neg ≠ 0 → ∀ i, ∃ t, window i t ∧ 2*d i t < n i t-m i t) :
    (∀ i, ∃ t, window i t ∧ d i t < e) ∨
    (∀ i, ∃ t, window i t ∧ -e < d i t) := by
  by_cases h : neg = 0
  · right
    intro i
    obtain ⟨t, ht, hd⟩ := exitPos (by omega) i
    obtain ⟨_, hm, hn, _⟩ := bounds i t ht
    exact ⟨t, ht, by linarith⟩
  · left
    intro i
    obtain ⟨t, ht, hd⟩ := exitNeg h i
    obtain ⟨hm, _, _, hn⟩ := bounds i t ht
    exact ⟨t, ht, by linarith⟩

end SquarePeg
