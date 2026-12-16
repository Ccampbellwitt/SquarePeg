import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Signed counts for ordered contacts

The two computations use integer degrees. The first word records the
eligible transverse edge hits. The second records the traversals of
the lens between its two boundary arcs, ignoring returns to the same
arc. The identification with the geometric degrees is made on paper.
-/

namespace SquarePeg.OrderedMarks

def net : List Bool → ℤ
  | [] => 0
  | true :: w => net w + 1
  | false :: w => net w - 1

/-- An edge hit of positive sign enters the suffix when the test is
pushed towards the diagonal. A negative hit leaves it. -/
def suffixSum : List Bool → ℤ
  | [] => 0
  | true :: w => suffixSum w + (net w + 1)
  | false :: w => suffixSum w - net w

theorem edge_before_diagonal (w : List Bool) :
    2 * suffixSum w = net w * (net w + 1) := by
  induction w with
  | nil => simp [suffixSum,net]
  | cons b w ih =>
    cases b <;> simp only [suffixSum,net] <;> linarith

/-- Keep exactly those edge hits whose signed diagonal count on the
remaining arc equals the prescribed index k. -/
def selected (k : ℤ) : List Bool → ℤ
  | [] => 0
  | true :: w => selected k w + if net w + 1 = k then 1 else 0
  | false :: w => selected k w - if net w = k then 1 else 0

theorem select_index (k : ℤ) (w : List Bool) :
    selected k w = (if k ≤ net w then 1 else 0) - (if k ≤ 0 then 1 else 0) := by
  induction w with
  | nil => simp [selected,net]
  | cons b w ih =>
    cases b <;> simp only [selected,net,ih] <;> split_ifs <;> omega

theorem select_one (w : List Bool) (m : net w = 0 ∨ net w = 1) :
    selected 1 w = net w := by
  rw [select_index]
  split_ifs <;> omega

/-- An ascending traversal can take any initial block of the ordered
levels. A descending traversal can take at most one and reverses its sign. -/
def up (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n+1), f i

def down (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | n+1 => f (n+1) - f n

theorem up_down (f : ℕ → ℤ) : up (down f) = f := by
  funext n
  induction n with
  | zero => simp [up, down]
  | succ n ih =>
    unfold up at *
    rw [Finset.sum_range_succ,ih,down]
    omega

theorem down_up (f : ℕ → ℤ) : down (up f) = f := by
  funext n
  cases n with
  | zero => simp [up,down]
  | succ n =>
    simp only [down,up]
    rw [Finset.sum_range_succ]
    omega

def ordered : List Bool → ℕ → ℤ
  | [] => fun n => if n = 0 then 1 else 0
  | true :: w => up (ordered w)
  | false :: w => down (ordered w)

-- Cancellation works in arbitrary order.
private def pos (n : ℕ) : ℕ → ℤ := up^[n] (ordered [])
private def neg (n : ℕ) : ℕ → ℤ := down^[n] (ordered [])

private def series : ℤ → ℕ → ℤ
  | .ofNat n => pos n
  | .negSucc n => neg (n+1)

private theorem step (i : ℤ) : series (i+1) = up (series i) := by
  cases i with
  | ofNat n =>
    change up^[n+1] (ordered []) = up (up^[n] (ordered []))
    rw [Function.iterate_succ_apply']
  | negSucc n =>
    have aux : series (Int.negSucc n + 1) = neg n := by
      cases n <;> rfl
    rw [aux]
    change neg n = up (down^[n+1] (ordered []))
    rw [Function.iterate_succ_apply', up_down]
    rfl

private theorem series_eq (w : List Bool) : ordered w = series (net w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [net,ordered,ih]
      conv => lhs; arg 1; rw [← sub_add_cancel (net w) 1,step]
      rw [down_up]
    · simp only [net,ordered,ih,step]

/-- A net crossing count of one forces degree one for every number
of strictly increasing lens levels. -/
theorem ordered_one (w : List Bool) (m : net w = 1) (k : ℕ) :
    ordered w k = 1 := by
  rw [series_eq,m]
  change up (ordered []) k = 1
  unfold up
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [ordered]
  · intro n _ hn
    simp [ordered,hn]

end SquarePeg.OrderedMarks
