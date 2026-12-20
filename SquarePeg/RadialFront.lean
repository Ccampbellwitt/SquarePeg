import SquarePeg.RadialWord

/-!
# Alternating signs before one of two classes ends

As long as both classes remain, no third class is allowed.
The class ending later can have arbitrarily many extra hits.
-/
namespace SquarePeg.RadialWord
open Axial

variable {α : Type*} {x y : α} {u v w : Word α} {b : Bool}

def Has (x : α) (w : Word α) := x ∈ w.map Prod.fst
def Front (x y : α) : Word α → Prop
  | [] => True
  | a :: w =>
    (Has x (a :: w) → Has y (a :: w) → a.1 = x ∨ a.1 = y) ∧ Front x y w

theorem Front.tail {a : α × Bool} (h : Front x y (a :: w)) : Front x y w :=
  (show _ ∧ _ from h).2

theorem Front.head {a : α × Bool} (h : Front x y (a :: w))
    (p : Has x (a :: w)) (q : Has y (a :: w)) : a.1 = x ∨ a.1 = y :=
  (show _ ∧ _ from h).1 p q

theorem Front.swap (h : Front x y w) : Front y x w := by
  induction w with
  | nil => trivial
  | cons a w ih => exact ⟨fun q p => (h.head p q).symm,ih h.tail⟩

variable [DecidableEq α]

theorem has (h : ordered w [x] ≠ 0) : Has x w :=
  List.singleton_sublist.mp (ordered_sublist h)

omit [DecidableEq α] in
theorem hasOther (e : x ≠ y) (h : Has y ((x,b) :: w)) : Has y w :=
  (List.mem_cons.mp h).resolve_left e.symm

omit [DecidableEq α] in
theorem forced_next (f : Fresh ((x,b) :: w)) (a : Alt b ((x,b) :: w))
    (p : Front x y w) (m : Has x w) (n : Has y w) :
    ∃ v, w = (y,!b) :: v := by
  cases w with
  | nil => cases m
  | cons z w =>
    rcases z with ⟨t,d⟩
    have u : t = y := (p.head m n).resolve_left (Ne.symm f.diff)
    rw [Alt,Alt] at a
    exact ⟨w,by rw [u, a.2.1]⟩

/-- A positive first entry and the opposite total signs cannot coexist
if the two classes lead until one is exhausted. -/
theorem impossible {w : Word α} (e : x ≠ y)
    (f : Fresh ((x,true) :: w)) (a : Alt true ((x,true) :: w))
    (p : Front x y w) (m : Has y w)
    (qx : ordered w [x] < 0) (qy : 0 ≤ ordered w [y]) : False := by
  obtain ⟨v,rfl⟩ := forced_next f a p (has qx.ne) m
  simp [ordered,e.symm,sign] at qx qy
  have h : 0 < ordered v [y] := by omega
  obtain ⟨u,rfl⟩ := forced_next f.tail a.2 p.tail.swap (has h.ne') (has qx.ne)
  simp [ordered,e,sign] at qx h
  refine impossible (w := u) e f.tail.tail a.2.2 p.tail.tail ?_ ?_ ?_
  · exact has (by omega)
  · omega
  · omega
termination_by w.length

theorem wrong_start (e : x ≠ y) (f : Fresh ((x,true) :: w))
    (a : Alt true ((x,true) :: w)) (p : Front x y ((x,true) :: w))
    (m : Has y ((x,true) :: w)) (qx : ordered ((x,true) :: w) [x] ≤ 0)
    (qy : 0 ≤ ordered ((x,true) :: w) [y]) : False := by
  simp [ordered,e,sign] at qx qy
  exact impossible e f a p.tail (hasOther e m) (by omega) qy

theorem signed_pair (e : x ≠ y) (f : Fresh w) (a : Alt true w) (p : Front x y w)
    (qx : ordered w [x] = 1) (qy : ordered w [y] = -1) :
    ordered w [x,y] = -1 := by
  have m : Has x w := has (by omega)
  have n : Has y w := has (by omega)
  cases w with
  | nil => cases m
  | cons z w =>
    rcases z with ⟨t,b⟩
    have b' : true = b := a.1
    subst b
    have t' : t = x ∨ t = y := p.head m n
    rcases t' with t' | t'
    · subst t
      have r := hasOther e n
      simp [ordered,e,sign] at qx qy
      have zero : ordered w [x,y] = 0 := by
        by_cases k : Has x w
        · obtain ⟨v,rfl⟩ := forced_next f a p.tail k r
          have l := hasOther e.symm k
          rw [ordered,if_neg e.symm,add_zero]
          by_cases u : Has y v
          · obtain ⟨v',rfl⟩ := forced_next f.tail a.2 p.tail.tail.swap u l
            exact (wrong_start e f.tail.tail a.2.2 p.tail.tail u
              (by simpa [ordered,e.symm] using qx.le)
              (by simp [ordered,sign] at qy ⊢; omega)).elim
          exact absent (t := y) (by simp) u
        exact absent (t := x) (by simp) k
      simp [ordered,sign,zero,qy]
    · subst t
      exact (wrong_start e.symm f a p.swap m (by omega) (by omega)).elim

end SquarePeg.RadialWord
