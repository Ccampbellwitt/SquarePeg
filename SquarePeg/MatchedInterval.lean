import Mathlib.Data.Int.Basic

/-! A positive change in a noncrossing matching. -/
namespace SquarePeg.Exchange

/-- A forest on the half-open interval [a,b). Its first letter is paired
with k, leaving a nested forest and a disjoint suffix. -/
inductive MatchedForest (pair : ℕ → ℕ → Prop) : ℕ → ℕ → Prop where
  | empty (a : ℕ) : MatchedForest pair a a
  | cons {a k b : ℕ} (hak : a < k) (hkb : k < b) (hp : pair a k)
      (inner : MatchedForest pair (a+1) k) (tail : MatchedForest pair (k+1) b) :
      MatchedForest pair a b

/-- States are measured at cuts, so a letter at index i contributes
s (i+1) - s i. A positive change across a forest occurs across some
matched pair including its interior, with precisely one endpoint inside. -/
theorem MatchedForest.positive_interval {pair : ℕ → ℕ → Prop}
    {a b : ℕ} (forest : MatchedForest pair a b)
    (inside : ℕ → Prop) (s : ℕ → ℤ)
    (outside : ∀ i, ¬ inside i → s (i+1) = s i)
    (cancel : ∀ i j, pair i j → inside i → inside j →
      s (i+1) - s i + (s (j+1) - s j) = 0)
    (pos : s a < s b) :
    ∃ i j, a ≤ i ∧ i < j ∧ j < b ∧ pair i j ∧ s i < s (j+1) ∧
      ((inside i ∧ ¬ inside j) ∨ (¬ inside i ∧ inside j)) := by
  induction forest with
  | empty => omega
  | @cons a k b hak hkb hp _ _ ih₁ ih₂ =>
    by_cases ht : s (k+1) < s b
    · obtain ⟨i,j,hi,hl,hj,hp',hs,he⟩ := ih₂ ht
      exact ⟨i,j,by omega,hl,hj,hp',hs,he⟩
    by_cases hm : s (a+1) < s k
    · obtain ⟨i,j,hi,hl,hj,hp',hs,he⟩ := ih₁ hm
      exact ⟨i,j,by omega,hl,by omega,hp',hs,he⟩
    refine ⟨a,k,le_rfl,hak,hkb,hp,by omega,?_⟩
    by_cases ha : inside a
    · left
      refine ⟨ha, fun hk => ?_⟩
      have := cancel a k hp ha hk
      omega
    right
    refine ⟨ha, ?_⟩
    by_cases hk : inside k
    · exact hk
    have h₁ := outside a ha
    have h₂ := outside k hk
    omega

end SquarePeg.Exchange
