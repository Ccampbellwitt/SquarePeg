import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Rewriting in one peripheral double cover

Choose a puncture and toggle the sheet at each of its letters. There
is one doubled peripheral generator and there are two lifts of each
other peripheral generator. Rewriting works on arbitrary spellings,
so no choice of reductions or cyclic rotations is needed.
-/
namespace SquarePeg.PegScale.NodeWord
open FreeGroup

abbrev Word (α : Type) := List (α × Bool)
variable {α : Type}

abbrev Above (a : α) := Option ({x : α // x ≠ a} × Bool)

/-- A positive occurrence of the selected letter emits the double
generator on sheet one. A negative occurrence emits on sheet zero. -/
def step [DecidableEq α] (a : α) (b : Bool) (x : α × Bool) :
    Bool × Word (Above a) :=
  if h : x.1 = a then
    (!b, if b = x.2 then [(none,x.2)] else [])
  else
    (b, [(some (⟨x.1,h⟩,b),x.2)])

def read [DecidableEq α] (a : α) (b : Bool) : Word α → Bool × Word (Above a)
  | [] => (b,[])
  | x :: l =>
      let g := step a b x
      let k := read a g.1 l
      (k.1,g.2 ++ k.2)

def shift (a : α) (b : Bool) : FreeGroup α :=
  if b then of a else 1

def downstairs (a : α) : Above a → FreeGroup α
  | none => of a * of a
  | some (x,b) => shift a b * of x.val * (shift a b)⁻¹

def single (x : α × Bool) : FreeGroup α := if x.2 then of x.1 else (of x.1)⁻¹

theorem cons_word (x : α × Bool) (l : Word α) :
    mk (x :: l) = single x * mk l := by
  rcases x with ⟨x,_|_⟩ <;> rfl

theorem step_projection [DecidableEq α] (a : α) (b : Bool) (x : α × Bool) :
    lift (downstairs a) (mk (step a b x).2) * shift a (step a b x).1 =
      shift a b * single x := by
  rcases x with ⟨x,s⟩
  by_cases h : x = a
  · subst x
    cases b <;> cases s <;>
      simp [step, shift, lift.mk, downstairs, single]
  · cases b <;> cases s <;>
      simp [step, h, shift, lift.mk, downstairs, single]
    group

/-- For a closed lift this is projection up to conjugation. -/
theorem projection [DecidableEq α] (a : α) (b : Bool) (l : Word α) :
    lift (downstairs a) (mk (read a b l).2) * shift a (read a b l).1 =
      shift a b * mk l := by
  induction l generalizing b with
  | nil => simp [read, ← one_eq_mk]
  | cons x l ih =>
    rw [cons_word]
    simp only [read]
    rw [← mul_mk, _root_.map_mul, mul_assoc, ih, ← mul_assoc, step_projection, mul_assoc]

theorem trivial_projection [DecidableEq α] (a : α) (b : Bool) (l : Word α)
    (closed : (read a b l).1 = b) (triv : mk (read a b l).2 = 1) :
    mk l = 1 := by
  have h := projection a b l
  rw [triv,_root_.map_one,one_mul,closed] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

end SquarePeg.PegScale.NodeWord
