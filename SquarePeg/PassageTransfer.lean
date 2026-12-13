import SquarePeg.NetExit
import Mathlib.Tactic.Ring

namespace SquarePeg.PassageTransfer

/-- A signature can have several runs. A common stable interval for the
runs transports all realized witnesses, in both directions. -/
theorem transport {S : Type} (runs : Finset ℕ) (tag : ℕ → S)
    (lo hi : ℕ → ℕ) (realized : ℕ → S → Prop)
    (cover : ∀ i s, realized i s ↔
      ∃ c ∈ runs, tag c = s ∧ lo c ≤ i ∧ i < hi c)
    (n m : ℕ) (room : (2*runs.card+1)*m ≤ n) :
    ∃ start, start+m ≤ n ∧ ∀ i j : ℕ,
      start ≤ i → i < start+m → start ≤ j → j < start+m →
      ∀ s, realized i s → realized j s := by
  obtain ⟨k,hk,stable⟩ := NetExit.stable_block runs lo hi m
  have bound := Nat.mul_le_mul_right m (show k+1 ≤ 2*runs.card+1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at bound
  refine ⟨k*m, by omega, ?_⟩
  intro i j hi₁ hi₂ hj₁ hj₂ s hs
  obtain ⟨c,hc,ht,hmem⟩ := (cover i s).mp hs
  have move := stable c hc
  have hi' := move i hi₁ (by simpa [Nat.add_mul] using hi₂)
  have hj' := move j hj₁ (by simpa [Nat.add_mul] using hj₂)
  exact (cover j s).mpr ⟨c,hc,ht,hj'.mpr (hi'.mp hmem)⟩

/-- Grid complexity including the whole-passage masks and all gate pairs. -/
theorem passage_budget (B : ℕ) (h : 1 ≤ B) :
    2*((B^2+1)*(2*B+1))+1 ≤ 13*B^3 := by
  have h1 : 1 ≤ B^2 := by nlinarith
  have h2 : 1 ≤ B^3 := by nlinarith [Nat.mul_le_mul_right B h1]
  have hh := Nat.mul_le_mul (show B^2+1 ≤ 2*B^2 by omega) (show 2*B+1 ≤ 3*B by omega)
  nlinarith

/-- Actual angular coverage retained by matching endpoints in small cells. -/
theorem gate_padding (l r x y x' y' e : ℝ) (hx : |x'-x| ≤ e) (hy : |y'-y| ≤ e)
    (hl : x+e < l) (hr : r+e < y) : x' < l ∧ r < y' := by
  constructor
  · linarith [(abs_le.mp hx).2]
  · linarith [(abs_le.mp hy).1]

end SquarePeg.PassageTransfer
