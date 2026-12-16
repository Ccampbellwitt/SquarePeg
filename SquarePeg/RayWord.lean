import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Signed ordered pairs of crossings of two slits

The first bit of a letter selects X (false) or Y (true).
The second bit gives the sign. Accumulate the exponent sum
of Y and the signed count of pairs X before Y, the coefficient
of XY in the Magnus expansion. No commutativity of the word
is assumed.
-/

namespace SquarePeg.RayWord

abbrev Letters := List (Bool × Bool)

def sign (b : Bool) : ℤ := if b then 1 else -1

def scan : Letters → ℤ × ℤ
  | [] => (0,0)
  | (true,b) :: w => ((scan w).1 + sign b,(scan w).2)
  | (false,b) :: w => ((scan w).1,(scan w).2 + sign b * (scan w).1)

private theorem prefix_eq {u v : Letters} (eq : scan u = scan v) (w : Letters) :
    scan (w ++ u) = scan (w ++ v) := by
  induction w with
  | nil => exact eq
  | cons a w ih => rcases a with ⟨_ | _,b⟩ <;> simp [scan,ih]

private theorem cancel {u v : Letters} (h : FreeGroup.Red.Step u v) :
    scan u = scan v := by
  cases h with
  | @not p q a b =>
    apply prefix_eq
    cases a <;> cases b <;> simp [scan,sign]

/-- The signed ordered count is well defined on the free group.
In particular it can be computed on any reduced representative. -/
theorem scan_invariant {u v : Letters} (e : FreeGroup.mk u = FreeGroup.mk v) :
    scan u = scan v := by
  let F : FreeGroup Bool → ℤ × ℤ := Quot.lift scan (fun _ _ => cancel)
  exact congrArg F e

private theorem has_y {w : Letters} (nz : (scan w).1 ≠ 0) :
    ∃ p q b, w = p ++ (true,b) :: q := by
  induction w with
  | nil => exact (nz rfl).elim
  | cons a w ih =>
    rcases a with ⟨_ | _,b⟩
    · obtain ⟨p,q,c,eq⟩ := ih nz
      exact ⟨(false,b) :: p,q,c,by rw [eq,List.cons_append]⟩
    · exact ⟨[],w,b,rfl⟩

/-- Nonzero coefficient forces the two hits in order in every
representative, even if both signed single counts vanish. -/
theorem ordered_letters {u v : Letters} (e : FreeGroup.mk u = FreeGroup.mk v)
    (nz : (scan u).2 ≠ 0) :
    ∃ p q r b c, v = p ++ (false,b) :: (q ++ (true,c) :: r) := by
  rw [scan_invariant e] at nz
  clear e
  induction v with
  | nil => exact (nz rfl).elim
  | cons a v ih =>
    by_cases h : (scan v).2 = 0
    · rcases a with ⟨_ | _,b⟩
      · have hy : (scan v).1 ≠ 0 := by
          intro z
          exact nz (by simp [scan,h,z])
        obtain ⟨q,r,c,eq⟩ := has_y hy
        exact ⟨[],q,r,b,c,by rw [eq]; rfl⟩
      · exact (nz h).elim
    · obtain ⟨p,q,r,b,c,eq⟩ := ih h
      exact ⟨a :: p,q,r,b,c,by rw [eq,List.cons_append]⟩

end SquarePeg.RayWord
