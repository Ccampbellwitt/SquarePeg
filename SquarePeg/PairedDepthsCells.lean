import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Ring

/-! # Elementary cells of a finite subset of the cubic lattice -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

abbrev Axis := Fin 3
abbrev Node := Axis → ℤ
abbrev Cell := Node × Finset Axis

def dir (i : Axis) : Node := fun j => if j = i then 1 else 0

def Corner (p : Cell) (v : Node) : Prop :=
  ∀ i, v i = p.1 i ∨ (i ∈ p.2 ∧ v i = p.1 i + 1)

def cellsOn (X : Finset Node) : Finset Cell := by
  classical
  exact (X ×ˢ (univ : Finset (Finset Axis))).filter
    (fun p => ∀ v, Corner p v → v ∈ X)

def weight (p : Cell) : ℤ := (-1 : ℤ) ^ p.2.card

def euler (X : Finset Node) : ℤ := ∑ p ∈ cellsOn X, weight p

def Linked (S : Set Node) : Prop :=
  ∀ P : Node → Prop, (∀ x ∈ S, ∀ i, x + dir i ∈ S → (P x ↔ P (x + dir i))) →
    ∀ x ∈ S, ∀ y ∈ S, P x → P y

def Owns (r : Node → ℕ) (v : Node) (p : Cell) : Prop :=
  Corner p v ∧ ∀ w, Corner p w → r v ≤ r w

def owned (X : Finset Node) (r : Node → ℕ) (v : Node) : Finset Cell := by
  classical
  exact (cellsOn X).filter (Owns r v)

def count (X : Finset Node) (r : Node → ℕ) (v : Node) : ℤ :=
  ∑ p ∈ owned X r v, weight p

theorem lower_corner (p : Cell) : Corner p p.1 := fun _ => Or.inl rfl

@[simp] theorem mem_cellsOn {X : Finset Node} {p : Cell} :
    p ∈ cellsOn X ↔ ∀ v, Corner p v → v ∈ X := by
  classical
  simp only [cellsOn,mem_filter,mem_product,mem_univ,and_true]
  exact ⟨fun h => h.2,fun h => ⟨h _ (lower_corner p),h⟩⟩

@[simp] theorem mem_owned {X : Finset Node} {r : Node → ℕ} {v : Node} {p : Cell} :
    p ∈ owned X r v ↔ p ∈ cellsOn X ∧ Owns r v p := by
  classical
  exact mem_filter

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
