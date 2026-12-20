import SquarePeg.RadialClear

/-! The two far contacts in strict radial order. -/
namespace SquarePeg.RadialWord
open Axial FreeGroup

inductive Zone
  | a | t | A | T | U | V
  deriving DecidableEq

open Zone
abbrev Reading := Word Zone

def Avoid (x y : Zone) (w : Reading) := ¬ [x,y].Sublist (w.map Prod.fst)

structure Order (w : Reading) : Prop where
  short : ∀ z, z ≠ a → z ≠ t → Avoid z a w ∧ Avoid z t w
  before : Avoid U A w
  after : Avoid V T w

variable {w v : Reading} {z : Zone × Bool} {x y : Zone}

theorem Avoid.tail (p : Avoid x y (z :: w)) : Avoid x y w :=
  fun h => p (h.cons z.1)

theorem Order.tail (p : Order (z :: w)) : Order w :=
  ⟨fun s m n => ⟨(p.short s m n).1.tail,(p.short s m n).2.tail⟩,p.before.tail,p.after.tail⟩

theorem Avoid.first (p : Avoid z.1 y (z :: w)) (h : Has y (z :: w))
    (ne : z.1 ≠ y) : False :=
  p ((List.singleton_sublist.mpr (hasOther ne h)).cons₂ z.1)

theorem Order.initial (p : Order w) : First a t w := by
  induction w with
  | nil => trivial
  | cons z w ih =>
    refine ⟨fun h => ?_,ih p.tail⟩
    by_cases ma : z.1 = a
    · exact .inl ma
    by_cases mt : z.1 = t
    · exact .inr mt
    obtain ⟨qa,qt⟩ := p.short z.1 ma mt
    exact (h.elim (fun h => qa.first h ma) (fun h => qt.first h mt)).elim

theorem Order.outer (p : Order w) (q : ¬ (Has a w ∨ Has t w)) : Front A T w := by
  induction w with
  | nil => trivial
  | cons z w ih =>
    refine ⟨fun l r => ?_,ih p.tail (by simp [Has] at q ⊢; tauto)⟩
    rcases z with ⟨s,b⟩
    cases s with
    | a => exact (q (Or.inl (by simp [Has]))).elim
    | t => exact (q (Or.inr (by simp [Has]))).elim
    | A => exact .inl rfl
    | T => exact .inr rfl
    | U => exact (Avoid.first (z := (U,b)) p.before l (by simp)).elim
    | V => exact (Avoid.first (z := (V,b)) p.after r (by simp)).elim

theorem interlace (h : Alt true w) (f : Fresh w) (p : Order w)
    (pa : ordered w [a] = 0) (pt : ordered w [t] = 0)
    (qA : ordered w [A] = 1) (qT : ordered w [T] = -1) :
    ordered w [A,T] = -1 :=
  signed_pair (by decide) f h (p.outer (clear_first (by decide) f h p.initial pa pt)) qA qT

end SquarePeg.RadialWord
