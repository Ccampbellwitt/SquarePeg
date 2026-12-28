import SquarePeg.QuadrantComponent

/-! Finite signed transfer. Sum all jumps shared by the same two cells first.
The two boundary cycles are treated as source and sink. -/
namespace SquarePeg.SignedTransfers
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {J : V → V → ℤ}

def reached (J : V → V → ℤ) (s : V) : ℕ → Finset V
  | 0 => {s}
  | n+1 => let R := reached J s n
           R ∪ univ.filter (fun y => ∃ x ∈ R, 0 < J x y)

theorem monotone_reached (J : V → V → ℤ) (s : V) : Monotone (reached J s) :=
  monotone_nat_of_le_succ fun n => by rw [reached]; exact subset_union_left

omit [Fintype V] [DecidableEq V] in
theorem internal_cancel (skew : ∀ x y, J x y = - J y x) (R : Finset V) :
    ∑ x ∈ R, ∑ y ∈ R, J x y = 0 := by
  have e : ∑ x ∈ R, ∑ y ∈ R, J x y = -(∑ x ∈ R, ∑ y ∈ R, J x y) := by
    calc
      _ = ∑ x ∈ R, ∑ y ∈ R, -J y x :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => skew x y
      _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
  omega

theorem outgoing (skew : ∀ x y, J x y = -J y x)
    (start : 0 < ∑ y, J s y)
    (balance : ∀ x, x ≠ s → x ≠ t → ∑ y, J x y = 0)
    {R : Finset V} (hs : s ∈ R) (ht : t ∉ R) :
    ∃ x ∈ R, ∃ y ∉ R, 0 < J x y := by
  have pos : 0 < ∑ x ∈ R, ∑ y, J x y := by
    rw [sum_eq_single_of_mem s hs (fun x hx e => balance x e (by rintro rfl; contradiction))]
    exact start
  by_contra! no
  have le : ∑ x ∈ R, ∑ y, J x y ≤ ∑ x ∈ R, ∑ y ∈ R, J x y := by
    apply sum_le_sum
    intro x hx
    rw [← sum_sdiff (subset_univ R) (f := J x)]
    exact add_le_of_nonpos_left (sum_nonpos fun y hy => no x hx y (mem_sdiff.mp hy).2)
  exact (not_lt_of_ge (le.trans_eq (internal_cancel skew R))) pos

/-- At most card V - 1 positive transfers from source to sink. -/
theorem bounded_route (skew : ∀ x y, J x y = -J y x)
    (start : 0 < ∑ y, J s y)
    (balance : ∀ x, x ≠ s → x ≠ t → ∑ y, J x y = 0) :
    t ∈ reached J s (Fintype.card V - 1) := by
  have src (n : ℕ) : s ∈ reached J s n :=
    monotone_reached J s (Nat.zero_le n) (by simp [reached])
  have grow (n : ℕ) (hn : t ∉ reached J s n) :
      (reached J s n).card < (reached J s (n+1)).card := by
    obtain ⟨x,hx,y,hy,h⟩ := outgoing skew start balance (src n) hn
    apply card_lt_card
    refine ⟨monotone_reached J s (Nat.le_succ n),fun sub => hy (sub ?_)⟩
    rw [reached]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x,hx,h⟩)
  have size (n : ℕ) (hn : t ∉ reached J s n) : n + 1 ≤ (reached J s n).card := by
    induction n with
    | zero => simp [reached]
    | succ n ih =>
      have h : t ∉ reached J s n := fun e => hn (monotone_reached J s (Nat.le_succ n) e)
      exact (ih h).trans_lt (grow n h)
  by_contra bad
  have a := size _ bad
  have b := grow _ bad
  have c := card_le_univ (reached J s (Fintype.card V - 1 + 1))
  omega

/-- A cell with a single-valued argument has zero total corrected jump. -/
theorem cell_balance (c : ℕ → ℤ) (n : ℕ) (close : c n = c 0) :
    ∑ i ∈ range n, (c (i+1) - c i) = 0 := by
  rw [sum_range_sub,close,sub_self]

end SquarePeg.SignedTransfers
