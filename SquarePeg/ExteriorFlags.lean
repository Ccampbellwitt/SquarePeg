import Mathlib.Data.Int.Basic

/-!
# Balanced arrows for the exact exterior crossing sum

Each retained deletion of a square vertex has three possible targets.
In that geometric order they are the next vertex, the opposite vertex
and the preceding vertex. The degree argument uses only the parity of
each weight. The proof here takes arbitrary integer chord labels and
the gap carries of the three cyclic order types.
-/

namespace SquarePeg.ExteriorFlags

structure Arrows where
  next : ℤ
  opp : ℤ
  prev : ℤ

def none : Arrows := ⟨0,0,0⟩

/-- T is the sum of the two signed side labels. The other numbers
are the floors of the three lifts at the tested angular cut. -/
def flags (T c d b : ℤ) : Arrows :=
  ⟨if T = 0 then c % 2 else 0, if T = -1 then d % 2 else 0,
    if T = 0 then (1+b) % 2 else 0⟩

/-- The first argument is the current root, followed by the other
three in positive geometric order. -/
def evenAt (a b c d : Arrows) : Prop :=
  (a.next + a.opp + a.prev + b.prev + c.opp + d.next) % 2 = 0

def balanced (a b c d : Arrows) : Prop :=
  evenAt a b c d ∧ evenAt b c d a ∧ evenAt c d a b ∧ evenAt d a b c

/-- Positive order. The adjacent angular labels are l,m,r, with
m indexed by the current root. No cut floor requires a carry. -/
def pos (l m r : ℤ) := flags (l+r) (l+m) (l+m) (l+m)

private theorem positive_at {a b c d : ℤ} (h : a+b+c+d = 0) :
    evenAt (pos d a b) (pos a b c) (pos b c d) (pos c d a) := by
  simp only [evenAt,pos,flags]
  split_ifs <;> omega

theorem positive {a b c d : ℤ} (h : a+b+c+d = 0) :
    balanced (pos d a b) (pos a b c) (pos b c d) (pos c d a) :=
  ⟨positive_at h, positive_at (by omega), positive_at (by omega), positive_at (by omega)⟩

/-- Parameter order 0,2,1,3. Only roots 1 and 2 survive. Both
previous-neighbor lifts carry one. Only root 1 has a diagonal carry. -/
def first (l m r : ℤ) := flags (l+r) (l+m) (l+m+1) (l+m+1)
def second (l m r : ℤ) := flags (l+r) (l+m) (l+m) (l+m+1)

theorem mixed {a b c d : ℤ} (h : a+b+c+d = -1) :
    balanced none (first a b c) (second b c d) none := by
  unfold balanced
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [evenAt,none,first,second,flags] <;>
    split_ifs <;> omega

theorem reversed : balanced none none none none := by
  simp [balanced,evenAt,none]

theorem ellipse : (pos 0 0 0).next = 0 ∧ (pos 0 0 0).opp = 0 ∧
    (pos 0 0 0).prev = 1 := by decide

theorem opp_exact {T c d b : ℤ} :
    (flags T c d b).opp = 1 ↔ T = -1 ∧ d % 2 = 1 := by
  simp only [flags]
  split <;> omega

theorem acute_exact {T c d b : ℤ} :
    (flags T c d b).next = 1 ∨ (flags T c d b).prev = 1 ↔
      T = 0 ∧ (c % 2 = 1 ∨ b % 2 = 0) := by
  simp only [flags]
  split_ifs <;> omega

end SquarePeg.ExteriorFlags
