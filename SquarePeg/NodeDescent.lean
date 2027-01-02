import SquarePeg.NodeWord

/-!
# A finite test by successive peripheral double covers

Every letter of an input emits at most one letter. Choosing the
initial sheet to skip the first letter gives strict descent. If the
spelling is nontrivial, at most its length many tests are needed to
find a nonclosed lift. All covering geometry is separate.
-/
namespace SquarePeg.PegScale.NodeWord
open FreeGroup

variable {α : Type} [DecidableEq α]

theorem length_le (a : α) (b : Bool) (w : Word α) :
    (read a b w).2.length ≤ w.length := by
  induction w generalizing b with
  | nil => exact le_rfl
  | cons x l ih =>
    have bound : (step a b x).2.length ≤ 1 := by
      unfold step
      split
      · split <;> simp
      · simp
    simp only [read, List.length_append, List.length_cons]
    have := ih (step a b x).1
    omega

theorem shorter (x : α × Bool) (l : Word α) :
    (read x.1 (!x.2) (x :: l)).2.length < (x :: l).length := by
  rcases x with ⟨a,s⟩
  cases s <;> simp [read,step] <;> exact Nat.lt_succ_of_le (length_le _ _ _)

/-- Quantify over the two lifts of the loop and every choice of puncture. -/
def survives : ℕ → {α : Type} → [DecidableEq α] → Word α → Prop
  | 0, _, _, _ => True
  | n+1, _, _, w => ∀ a b, (read a b w).1 = b ∧ survives n (read a b w).2

theorem detection {n : ℕ} (w : Word α) (h : survives n w) (hn : w.length ≤ n) :
    mk w = 1 := by
  induction n generalizing α with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    rw [he,one_eq_mk]
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons x l =>
      rw [survives] at h
      obtain ⟨c,s⟩ := h x.1 (!x.2)
      exact trivial_projection x.1 (!x.2) _ c (ih _ s
        (Nat.le_of_lt_succ ((shorter x l).trans_le hn)))

theorem fails_test (w : Word α) (hne : mk w ≠ 1) : ¬survives w.length w :=
  fun h => hne (detection w h le_rfl)

/-- The commutator closes at the first level. -/
def comm (a b : α) : Word α := [(a,true),(b,true),(a,false),(b,false)]

theorem comm_first (a b : α) : survives 1 (comm a b) := by
  rw [survives]
  intro c i
  by_cases ha : a = c <;> by_cases hb : b = c <;>
    simp [comm, read, step, ha, hb, survives]

theorem comm_second {a b : α} (h : b ≠ a) : ¬survives 2 (comm a b) := by
  intro s
  rw [survives] at s
  have t := (s a false).2
  rw [survives] at t
  have := (t (some (⟨b,h⟩,false)) false).1
  simp [comm, read, step, h] at this

end SquarePeg.PegScale.NodeWord
