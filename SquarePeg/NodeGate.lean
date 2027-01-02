import SquarePeg.NodeCircuit
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Order

/-!
# Distributing angular mass around an oriented diagram

Crossings have two marks on a circle cut to a linear order. A
nondecreasing function on the marks of oscillation at most Q gives
a distribution of total mass Q, including any mass across the cut.
The crossing inequalities are tested by closed walks on crossings
alone. Each edge uses one height inequality and one order inequality.
-/

noncomputable section
namespace SquarePeg.PegScale.NodeGate
open Set

variable {C M : Type*} [LinearOrder M]

def jump (Q : ℝ) (a b : M) := if a < b then Q else 0

theorem jump_self (Q : ℝ) (a : M) : jump Q a a = 0 := if_neg (lt_irrefl a)

theorem jump_le {Q : ℝ} (hQ : 0 ≤ Q) (a b : M) : jump Q a b ≤ Q := by
  unfold jump
  split <;> trivial

theorem triangle {Q : ℝ} (hQ : 0 ≤ Q) (a b c : M) :
    jump Q a c ≤ jump Q a b + jump Q b c := by
  unfold jump
  split_ifs with h u v <;> first | linarith | order

def Mass (Q : ℝ) (P : M → ℝ) : Prop :=
  ∀ a b, P b ≤ P a + jump Q a b

theorem mass_iff {Q : ℝ} (hQ : 0 ≤ Q) (P : M → ℝ) :
    Mass Q P ↔ Monotone P ∧ ∀ a b, P b - P a ≤ Q := by
  constructor
  · intro h
    constructor
    · intro a b ab
      simpa [jump,not_lt.mpr ab] using h b a
    intro a b
    have u := h a b
    linarith [jump_le hQ a b]
  · rintro ⟨m,b⟩ a c
    unfold jump
    split
    · linarith [b a c]
    · rename_i h
      simpa using m (le_of_not_gt h)

structure Diagram (C M : Type*) where
  lower : C → M
  upper : C → M
  offset : C → ℝ

namespace Diagram

variable (D : Diagram C M)

def gap (Q : ℝ) (P : M → ℝ) (i : C) :=
  D.offset i + jump Q (D.upper i) (D.lower i) + P (D.upper i) - P (D.lower i)

def cost (Q e : ℝ) (i : C) :=
  D.offset i + jump Q (D.upper i) (D.lower i) - e

def edge (Q e : ℝ) (i j : C) :=
  D.cost Q e i + jump Q (D.lower i) (D.upper j)

theorem necessary {Q e : ℝ} {P : M → ℝ}
    (m : Mass Q P) (h : ∀ i, e ≤ D.gap Q P i) :
    Consistent (D.edge Q e) := by
  apply Potential.consistent (F := fun i => P (D.upper i))
  intro i j
  have u := h i
  unfold gap at u
  unfold edge cost
  linarith [m (D.lower i) (D.upper j)]

theorem sufficient {Q e : ℝ} (o : C) (hQ : 0 ≤ Q)
    (h : Consistent (D.edge Q e)) :
    ∃ P, Mass Q P ∧ ∀ i, e ≤ D.gap Q P i := by
  obtain ⟨F,c⟩ := h.potential o
  let f (a : M) (i : C) := F i + D.cost Q e i + jump Q (D.lower i) a
  let P (a : M) := sInf (range (f a))
  have n (a : M) : (range (f a)).Nonempty := ⟨_,o,rfl⟩
  have b (a : M) : BddBelow (range (f a)) := by
    refine ⟨F o - Q,?_⟩
    rintro _ ⟨i,rfl⟩
    have u := c i o
    unfold edge at u
    unfold f
    linarith [triangle hQ (D.lower i) a (D.upper o),jump_le hQ a (D.upper o)]
  have upper (a : M) (i : C) : P a ≤ f a i := csInf_le (b a) (mem_range_self i)
  refine ⟨P,?_,?_⟩
  · intro a t
    apply sub_le_iff_le_add.mp
    apply le_csInf (n a)
    rintro _ ⟨i,rfl⟩
    have u := upper t i
    unfold f at u ⊢
    linarith [triangle hQ (D.lower i) a t]
  intro i
  have l : F i ≤ P (D.upper i) := by
    apply le_csInf (n _)
    rintro _ ⟨j,rfl⟩
    have u := c j i
    unfold edge at u
    unfold f
    linarith
  have u := upper (D.lower i) i
  unfold f cost at u
  rw [jump_self] at u
  unfold gap
  linarith

theorem strict_iff [Finite C] (o : C) {Q : ℝ} (hQ : 0 ≤ Q) :
    (∃ P, Mass Q P ∧ ∀ i, 0 < D.gap Q P i) ↔
      ∃ e > 0, Consistent (D.edge Q e) := by
  classical
  letI := Fintype.ofFinite C
  constructor
  · rintro ⟨P,m,h⟩
    obtain ⟨i,_,b⟩ := Finset.exists_min_image Finset.univ (D.gap Q P)
      ⟨o,Finset.mem_univ o⟩
    exact ⟨_,h i,D.necessary m (fun j => b j (Finset.mem_univ j))⟩
  rintro ⟨e,p,h⟩
  obtain ⟨P,m,g⟩ := D.sufficient o hQ h
  exact ⟨P,m,fun i => p.trans_le (g i)⟩

end Diagram
end SquarePeg.PegScale.NodeGate
