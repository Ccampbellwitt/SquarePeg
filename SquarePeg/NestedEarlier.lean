import SquarePeg.NestedCross

/-! Every wall point inherits a strict comparison when there is no midpoint. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
open scoped Classical
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

def Earlier (j o : Test) (a : Sectors γ) (p q : Plane) :=
  if o = Test.F then leg o q < reading j a p else reading j a p < leg o q

def Before (j o : Test) (a : Sectors γ) (K L : Set Plane) (d : ℝ) :=
  ∀ x ∈ K, base j x = d → ∀ y ∈ L, base o y = d → Earlier j o a x y

theorem all_wall (h : Calibrated a) (g : Opposing j o) (ne : e ≠ 0)
    (i : Protected j a K) (v : Protected o a L)
    (s : Shields (project j a d e K) (project o a d e L))
    (n : ¬ Mid j o a K L)
    (pivot : ∃ p ∈ K, base j p = d ∧ ∀ q ∈ L, base o q = d → Earlier j o a p q) :
    Before j o a K L d := by
  obtain ⟨p,t,w,m⟩ := pivot
  intro x l k y r b
  have no : reading j a x ≠ leg o y := fun e =>
    n ⟨x,l,y,r,k.trans b.symm,e,middle h g (i.actual l) (v.actual r) (k.trans b.symm) e⟩
  have u := m y r b
  by_contra! a
  apply n
  apply forced h g ne i v s
  refine ⟨y,r,b,?_⟩
  unfold Earlier at a u
  split at a <;> rename_i c
  · rw [if_pos c] at u
    exact ⟨⟨x,l,k,lt_of_le_of_ne (not_lt.mp a) no⟩,⟨p,t,w,u⟩⟩
  rw [if_neg c] at u
  exact ⟨⟨p,t,w,u⟩,⟨x,l,k,lt_of_le_of_ne (not_lt.mp a) no.symm⟩⟩

end SquarePeg.Nested
