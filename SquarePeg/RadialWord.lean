import SquarePeg.AxialCount

/-! Reduced prefixes of the second reading, ordered by distance
to the missing corner. The signs alternate in this reading. -/
namespace SquarePeg.RadialWord
open Axial FreeGroup

variable {α : Type*} {v w : Word α} {s : Bool}

def Alt (s : Bool) : Word α → Prop
  | [] => True
  | (_,b) :: u => s = b ∧ Alt (!s) u

theorem Alt.step (a : Alt s w) (h : Red.Step w v) : Alt s v := by
  cases h with
  | @not p q z b =>
    induction p generalizing s with
    | nil =>
      rw [List.nil_append,Alt,Alt,Bool.not_not] at a
      exact a.2.2
    | cons x p ih =>
      rcases x with ⟨y,d⟩
      rw [List.cons_append,Alt] at a ⊢
      exact ⟨a.1,ih a.2⟩

theorem Alt.red (a : Alt s w) (h : Red w v) : Alt s v := by
  induction h with
  | refl => exact a
  | tail _ r ih => exact ih.step r

def Fresh (w : Word α) := (w.map Prod.fst).Chain' (· ≠ ·)


theorem Alt.fresh [DecidableEq α] (a : Alt s w) : Fresh (reduce w) := by
  have f := a.red (reduce.red (L := w))
  suffices ∀ (p v : Word α), reduce w = p ++ v → ∀ b, Alt b v → Fresh v from
    this [] (reduce w) rfl s f
  intro p v
  induction v generalizing p with
  | nil => simp [Fresh]
  | cons x v ih =>
    rcases x with ⟨z,d⟩
    cases v with
    | nil => simp [Fresh]
    | cons y v =>
      rcases y with ⟨t,r⟩
      intro e b h
      rw [Alt] at h
      have g := h.2
      rw [Alt, h.1] at g
      apply List.chain'_cons.mpr
      refine ⟨?_,ih (p ++ [(z,d)]) (by simpa using e) _ h.2⟩
      change z ≠ t
      intro j
      rw [← j,← g.1] at e
      exact reduce.not e

theorem Fresh.tail {x : α × Bool} (f : Fresh (x :: w)) : Fresh w :=
  List.Chain'.tail f

theorem Fresh.diff {x y : α × Bool} (f : Fresh (x :: y :: w)) : x.1 ≠ y.1 :=
  (List.chain'_cons.mp f).1

theorem Fresh.take (f : Fresh (w ++ v)) : Fresh w := by
  unfold Fresh at *
  rw [List.map_append] at f
  exact f.prefix (List.prefix_append _ _)

theorem Alt.take (a : Alt s (w ++ v)) : Alt s w := by
  induction w generalizing s with
  | nil => trivial
  | cons x w ih =>
    rcases x with ⟨z,d⟩
    rw [List.cons_append,Alt] at a
    exact ⟨a.1,ih a.2⟩

variable [DecidableEq α] {l : List α} {t : α}

theorem absent (m : t ∈ l) (h : t ∉ w.map Prod.fst) : ordered w l = 0 := by
  by_contra ne
  exact h ((ordered_sublist ne).subset m)

theorem trim (w : Word α) (l : List α) (h : t ∉ v.map Prod.fst) :
    ordered (w ++ v) (l ++ [t]) = ordered w (l ++ [t]) := by
  induction w generalizing l with
  | nil =>
    rw [List.nil_append,absent (by simp) h]
    cases l <;> rfl
  | cons a w ih =>
    rcases a with ⟨x,b⟩
    cases l with
    | nil => simp [ordered]; exact ih []
    | cons y l =>
      rw [List.cons_append,List.cons_append,ordered,ordered,ih l]
      have e := ih (y :: l)
      rw [List.cons_append] at e
      rw [e]

theorem prefix_unit {a : α × Bool} {r : Word α} (h : Alt s r)
    (e : reduce r = (w ++ [a]) ++ v) (m : a.1 ∉ v.map Prod.fst) :
    Fresh (w ++ [a]) ∧
      (ordered r ((w ++ [a]).map Prod.fst) = 1 ∨
       ordered r ((w ++ [a]).map Prod.fst) = -1) := by
  have f := h.fresh
  rw [e] at f
  refine ⟨f.take,?_⟩
  rw [ordered_reduce r (l := (w ++ [a]).map Prod.fst) f.take, e, List.map_append,
    List.map_singleton, trim _ _ m]
  simpa only [List.map_append, List.map_singleton] using ordered_full (w ++ [a])

end SquarePeg.RadialWord
