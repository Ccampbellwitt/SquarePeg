import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Difference inequalities between crossings

The edge costs are real. A specified margin can be subtracted from
every edge before this test. We allow loops of length one and walks
which visit a vertex repeatedly.
-/

noncomputable section
namespace SquarePeg.PegScale.NodeGate
open Set

variable {C : Type*}

inductive Travel (w : C → C → ℝ) (start : C) : C → ℝ → Prop
  | empty : Travel w start start 0
  | step {i : C} {x : ℝ} (path : Travel w start i x) (j : C) :
      Travel w start j (x+w i j)

def Consistent (w : C → C → ℝ) : Prop :=
  ∀ i x, Travel w i i x → 0 ≤ x

def Potential (w : C → C → ℝ) (F : C → ℝ) : Prop :=
  ∀ i j, F j ≤ F i + w i j

theorem Travel.bound {w : C → C → ℝ} {F : C → ℝ} {i j : C} {x : ℝ}
    (p : Travel w i j x) (h : Potential w F) : F j ≤ F i + x := by
  induction p with
  | empty => simp
  | @step u _ _ v ih => linarith [h u v]

theorem Potential.consistent {w : C → C → ℝ} {F : C → ℝ}
    (h : Potential w F) : Consistent w := by
  intro i x p
  linarith [p.bound h]

theorem Consistent.potential {w : C → C → ℝ} (h : Consistent w) (o : C) :
    ∃ F, Potential w F := by
  let S (i : C) := {x : ℝ | Travel w o i x}
  have n (i : C) : (S i).Nonempty := ⟨_,Travel.empty.step i⟩
  have b (i : C) : BddBelow (S i) := by
    refine ⟨-w i o,?_⟩
    intro x px
    have y := h o _ (Travel.step px o)
    linarith
  refine ⟨fun i => sInf (S i),?_⟩
  intro i j
  apply sub_le_iff_le_add.mp
  apply le_csInf (n i)
  intro x px
  exact sub_le_iff_le_add.mpr (csInf_le (b j) (Travel.step px j))

theorem two_step {w : C → C → ℝ} (h : Consistent w) (i j : C) :
    0 ≤ w i j + w j i := by
  simpa using h i _ ((Travel.empty.step j).step i)

end SquarePeg.PegScale.NodeGate
