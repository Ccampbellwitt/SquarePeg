import SquarePeg.PairedDepthsCancel
import Mathlib.Data.Int.Interval

/-! # Finite rectangular grids and their coordinate planes -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

def box (n : ℕ) : Finset Node := Fintype.piFinset (fun _ => Icc (0:ℤ) n)

def wall (n : ℕ) (i : Axis) (b : ℤ) := (box n).filter (fun v => v i = b)

def Adjoins (v w : Node) := ∃ i, w = v + dir i ∨ v = w + dir i

variable {v w : Node} {n : ℕ} {i : Axis} {d b : ℤ}

@[simp] theorem mem_box : v ∈ box n ↔ ∀ j, 0 ≤ v j ∧ v j ≤ n := by
  simp [box,Fintype.mem_piFinset]

theorem mem_wall : v ∈ wall n i b ↔ v ∈ box n ∧ v i = b := mem_filter

theorem wall_sub (n : ℕ) (i : Axis) (b : ℤ) : wall n i b ⊆ box n :=
  filter_subset _ _

theorem move_mem_box (hv : v ∈ box n) (l : 0 ≤ v i + d) (h : v i + d ≤ n) :
    move v i d ∈ box n := by
  apply mem_box.mpr
  intro j
  by_cases e : j = i
  · subst j; simpa using And.intro l h
  rw [move_ne _ _ e]
  exact mem_box.mp hv j

theorem move_one (v : Node) (i : Axis) : move v i 1 = v + dir i := by
  funext j
  by_cases e : j = i <;> simp [move,dir,e]

theorem move_adjoins (v : Node) (i : Axis) (dz : d = 1 ∨ d = -1) :
    Adjoins v (move v i d) := by
  refine ⟨i,?_⟩
  rcases dz with rfl|rfl
  · exact Or.inl (move_one _ _)
  exact Or.inr (by simpa [move_one] using (move_move v i (-1)).symm)

theorem adjoins_close (h : Adjoins v w) : Near v w := by
  obtain ⟨i,e|e⟩ := h
  · subst w
    intro j
    by_cases a : j = i <;> simp [dir,a,abs_le]
  subst v
  intro j
  by_cases a : j = i <;> simp [dir,a,abs_le]

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
