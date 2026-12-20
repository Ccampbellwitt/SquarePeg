import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# Ordered crossing counts in a reduced word

A target lists the requested labels, without specifying crossing
signs. Each occurrence contributes the product of its signs.
-/
namespace SquarePeg.Axial
open FreeGroup

abbrev Word (α : Type*) := List (α × Bool)

def sign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

variable {α : Type*} [DecidableEq α]

def ordered : Word α → List α → ℤ
  | _, [] => 1
  | [], _ :: _ => 0
  | (x,b) :: w, y :: z =>
    ordered w (y :: z) + if x = y then sign b * ordered w z else 0

variable {u v : Word α} {l : List α}

theorem ordered_sublist (nz : ordered u l ≠ 0) : l.Sublist (u.map Prod.fst) := by
  induction u generalizing l with
  | nil => cases l <;> simp [ordered] at *
  | cons a w ih =>
    rcases a with ⟨x,b⟩
    cases l with
    | nil => simp
    | cons y z =>
      by_cases h : ordered w (y :: z) = 0
      · by_cases e : x = y
        · subst y
          exact (ih (l := z) (by intro f; simp [ordered,h,f] at nz)).cons₂ x
        simp [ordered,h,e] at nz
      exact (ih h).cons x

theorem ordered_full (w : Word α) : ordered w (w.map Prod.fst) = 1 ∨
    ordered w (w.map Prod.fst) = -1 := by
  induction w with
  | nil => simp [ordered]
  | cons a w ih =>
    rcases a with ⟨x,b⟩
    have h : ordered w (x :: w.map Prod.fst) = 0 := by
      by_contra nz
      simpa using (ordered_sublist nz).length_le
    cases b <;> rcases ih with e | e <;> simp [ordered,h,e,sign]

private theorem remove (x : α) (b : Bool) (w : Word α) (c : l.Chain' (· ≠ ·)) :
    ordered ((x,b) :: (x,!b) :: w) l = ordered w l := by
  cases l with
  | nil => simp [ordered]
  | cons y z =>
    by_cases e : x = y
    · subst y
      have f : ordered ((x,!b) :: w) z = ordered w z := by
        cases z with
        | nil => simp [ordered]
        | cons t z => simp [ordered,(List.chain'_cons.mp c).1]
      rw [ordered,f,ordered]
      simp
    simp [ordered,e]

theorem ordered_step (r : Red.Step u v) (c : l.Chain' (· ≠ ·)) :
    ordered u l = ordered v l := by
  cases r with
  | @not p q x b =>
    induction p generalizing l with
    | nil => exact remove x b q c
    | cons a p ih =>
      rcases a with ⟨y,d⟩
      cases l with
      | nil => simp [ordered]
      | cons t z =>
        rw [List.cons_append,List.cons_append,ordered,ordered,ih c,ih (l := z) c.tail]

theorem ordered_reduce (w : Word α) (c : l.Chain' (· ≠ ·)) :
    ordered w l = ordered (reduce w) l := by
  have h : Red w (reduce w) := reduce.red
  generalize reduce w = v at *
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans (ordered_step s c)

/-- Every letter in the reduced word can be tested simultaneously
with nonzero ordered count when adjacent retained labels differ. -/
theorem ordered_unit (w : Word α) (c : ((reduce w).map Prod.fst).Chain' (· ≠ ·)) :
    ordered w ((reduce w).map Prod.fst) = 1 ∨ ordered w ((reduce w).map Prod.fst) = -1 := by
  rw [ordered_reduce w c]
  exact ordered_full _

end SquarePeg.Axial
