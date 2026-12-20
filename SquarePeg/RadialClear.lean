import SquarePeg.RadialFront

/-! Two alternatives for the initial block of the radial word. -/
namespace SquarePeg.RadialWord
open Axial

variable {α : Type*} {x y : α} {w : Word α}

def First (x y : α) : Word α → Prop
  | [] => True
  | z :: w => (Has x (z :: w) ∨ Has y (z :: w) → z.1 = x ∨ z.1 = y) ∧ First x y w

theorem First.head {z : α × Bool} (p : First x y (z :: w))
    (m : Has x (z :: w) ∨ Has y (z :: w)) : z.1 = x ∨ z.1 = y :=
  (show _ ∧ _ from p).1 m

theorem First.tail {z : α × Bool} (p : First x y (z :: w)) : First x y w :=
  (show _ ∧ _ from p).2

theorem First.swap (p : First x y w) : First y x w := by
  induction w with
  | nil => trivial
  | cons z w ih => exact ⟨fun h => (p.head h.symm).symm,ih p.tail⟩

theorem First.front (p : First x y w) : Front x y w := by
  induction w with
  | nil => trivial
  | cons z w ih => exact ⟨fun h _ => p.head (.inl h),ih p.tail⟩

variable [DecidableEq α]

private theorem starts (e : x ≠ y) (f : Fresh ((x,true) :: w))
    (a : Alt true ((x,true) :: w)) (p : First x y ((x,true) :: w))
    (qx : ordered ((x,true) :: w) [x] = 0) (qy : ordered ((x,true) :: w) [y] = 0) :
    False := by
  suffices Has y ((x,true) :: w) from wrong_start e f a p.front this qx.le qy.ge
  simp [ordered,sign] at qx
  have q : Has x w := has (by omega)
  cases w with
  | nil => cases q
  | cons z w =>
    have t := (p.tail.head (.inl q)).resolve_left f.diff.symm
    simp [Has,t]

theorem clear_first (e : x ≠ y) (f : Fresh w) (a : Alt true w) (p : First x y w)
    (qx : ordered w [x] = 0) (qy : ordered w [y] = 0) :
    ¬ (Has x w ∨ Has y w) := by
  intro h
  cases w with
  | nil => simp [Has] at h
  | cons z w =>
    rcases z with ⟨t,b⟩
    have b' : true = b := a.1
    subst b
    have t' : t = x ∨ t = y := p.head h
    rcases t' with t' | t'
    · subst t
      exact starts e f a p qx qy
    subst t
    exact starts e.symm f a p.swap qy qx

end SquarePeg.RadialWord
