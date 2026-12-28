import SquarePeg.PairedDepthsOwnership
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Group.Abs

/-!
# Pairing a cell with an adjacent prism

The lower corner of a prism depends on which direction along the
axis we use. Its vertices are the two translates of the flat face.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

def move (v : Node) (i : Axis) (d : ℤ) : Node := fun j => if j = i then v j+d else v j

def Near (w v : Node) : Prop := ∀ j, |w j-v j| ≤ 1

def prism (p : Cell) (i : Axis) (d : ℤ) : Cell :=
  (move p.1 i (min d 0), insert i p.2)

def flat (q : Cell) (i : Axis) (d : ℤ) : Cell :=
  (move q.1 i (-(min d 0)), q.2.erase i)

variable {v w : Node} {p q : Cell} {i : Axis} {d : ℤ}

@[simp] theorem move_eq (x : Node) (i : Axis) (z : ℤ) : move x i z i = x i+z :=
  if_pos rfl

theorem move_ne (x : Node) (z : ℤ) {j i : Axis} (h : j ≠ i) : move x i z j = x j :=
  if_neg h

@[simp] theorem move_move (x : Node) (i : Axis) (z : ℤ) :
    move (move x i z) i (-z) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [move_ne _ _ h]

theorem corner_near (a : Corner p w) (b : Corner p v) : Near w v := by
  intro j
  rw [abs_le]
  rcases a j with ha|⟨_,ha⟩ <;> rcases b j with hb|⟨_,hb⟩ <;> omega

theorem fixed_coordinate (a : Corner p v) (h : i ∉ p.2) : v i = p.1 i :=
  (a i).resolve_right (fun q => h q.1)

theorem prism_corner (h : i ∉ p.2) (dz : d = 1 ∨ d = -1) :
    Corner (prism p i d) v ↔ Corner p v ∨ ∃ w, Corner p w ∧ v = move w i d := by
  have away (j : Axis) (hj : j ≠ i) :
      (v j = (prism p i d).1 j ∨
          (j ∈ (prism p i d).2 ∧ v j = (prism p i d).1 j+1)) ↔
        (v j = p.1 j ∨ (j ∈ p.2 ∧ v j = p.1 j+1)) := by
    simp [prism,move_ne _ _ hj,hj]
  constructor
  · intro a
    have m := a i
    simp only [prism,move_eq] at m
    have cases : v i = p.1 i ∨ v i = p.1 i+d := by omega
    rcases cases with e|e
    · left
      intro j
      by_cases k : j = i
      · subst j; exact Or.inl e
      exact (away j k).mp (a j)
    right
    refine ⟨move v i (-d),?_,by simpa using (move_move v i (-d)).symm⟩
    intro j
    by_cases k : j = i
    · subst j; left; rw [move_eq,e]; omega
    rw [move_ne _ _ k]
    exact (away j k).mp (a j)
  intro a j
  by_cases k : j = i
  · subst j
    have m : v i = p.1 i ∨ v i = p.1 i+d := by
      rcases a with a|⟨w,b,rfl⟩
      · exact Or.inl (fixed_coordinate a h)
      exact Or.inr (by rw [move_eq,fixed_coordinate b h])
    simp only [prism,move_eq,mem_insert_self,true_and]
    omega
  apply (away j k).mpr
  rcases a with a|⟨w,b,e⟩
  · exact a j
  rw [e,move_ne _ _ k]
  exact b j

@[simp] theorem flat_prism (p : Cell) (i : Axis) (d : ℤ) (h : i ∉ p.2) :
    flat (prism p i d) i d = p := by
  simp [flat,prism,h]

@[simp] theorem prism_flat (q : Cell) (i : Axis) (d : ℤ) (h : i ∈ q.2) :
    prism (flat q i d) i d = q := by
  have eq := move_move q.1 i (-(min d 0))
  rw [neg_neg] at eq
  simp [prism,flat,eq,insert_erase h]

theorem weight_prism (p : Cell) (i : Axis) (d : ℤ) (h : i ∉ p.2) :
    weight (prism p i d) = -weight p := by
  simp [weight,prism,card_insert_of_notMem h,pow_succ]

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
