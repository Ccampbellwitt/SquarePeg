import SquarePeg.AxialNormal

/-!
# Selecting an X with all earlier X counts zero at other levels

The state records the signed prefix counts at every level other
than k, or just at specified levels. Opposite neighboring crossings
give the same state after their deletion. In a tested pair the two
deleted contributions are weighted by the very same prefix state.
-/
namespace SquarePeg.Axial
open FreeGroup

def tick (k : ℤ) (a : Hit) (f : ℤ → ℤ) : ℤ → ℤ :=
  fun j => if 0 < j ∧ j < k ∧ a.1 = (j,true) then f j + sign a.2 else f j

noncomputable def chosen (k : ℤ) (a : Hit) (f : ℤ → ℤ) : ℤ := by
  classical
  exact if a.1 = (k,true) ∧ f = 0 then sign a.2 else 0

noncomputable def score (k : ℤ) (f : ℤ → ℤ) : Row → ℤ
  | [] => 0
  | a :: w => chosen k a f + score k (tick k a f) w

variable {w v : Row}

theorem tick_cancel (k : ℤ) (z : Label) (b : Bool) (f : ℤ → ℤ) :
    tick k (z,!b) (tick k (z,b) f) = f := by
  funext j
  simp only [tick,sign_not]
  split <;> simp

theorem tick_fixed (k : ℤ) (b : Bool) (f : ℤ → ℤ) :
    tick k ((k,true),b) f = f := by
  funext j
  simp only [tick]
  split
  · next h => have e : k = j := congrArg Prod.fst h.2.2
              omega
  · rfl

theorem score_step (k : ℤ) (f : ℤ → ℤ) (r : Red.Step w v) :
    score k f w = score k f v := by
  cases r with
  | @not p q z b =>
    induction p generalizing f with
    | nil =>
      rw [List.nil_append,List.nil_append,score,score,tick_cancel]
      by_cases h : z = (k,true)
      · subst z
        rw [tick_fixed]
        by_cases e : f = 0 <;> simp [chosen,e]
      simp [chosen,h]
    | cons a p ih => rw [List.cons_append,List.cons_append,score,score,ih]

theorem score_reduce (k : ℤ) (f : ℤ → ℤ) (w : Row) :
    score k f w = score k f (reduce w) := by
  have h : Red w (reduce w) := reduce.red
  generalize reduce w = v at *
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans (score_step k f s)

theorem score_flight (k i : ℤ) (f : ℤ → ℤ) (b : Bool) (n : ℕ) (w : Row) :
    score k f (flight i b n ++ w) = score k f w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e : tick k (edge i b) f = f := by funext; simp [tick,edge]
    rw [flight,List.cons_append,score,e,ih]
    simp [chosen,edge]

theorem index_flight (k i : ℤ) (b : Bool) (n : ℕ) (w : Row) :
    ordered (flight i b n ++ w) [(k,true)] = ordered w [(k,true)] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [flight,edge,ordered,ih]

theorem score_normal (k : ℤ) : score k 0 (normal k) = 1 := by
  rw [normal,route,route,score_flight,score,tick_fixed]
  have h := score_flight k k 0 (decide (k < 0)) (0-k).natAbs []
  rw [List.append_nil] at h
  rw [h]
  simp [score,chosen,sign]

theorem index_normal (k j : ℤ) :
    ordered (normal k) [(j,true)] = if k = j then 1 else 0 := by
  rw [normal,route,route,index_flight,ordered]
  have h := index_flight j k (decide (k < 0)) (0-k).natAbs []
  rw [List.append_nil] at h
  rw [h]
  simp [ordered,sign]

theorem middle_degree (k : ℤ) (e : reduce w = normal k) :
    score k 0 w = 1 ∧ ∀ j : ℤ, ordered w [(j,true)] = if k = j then 1 else 0 := by
  constructor
  · rw [score_reduce,e,score_normal]
  intro j
  rw [ordered_reduce w (l := [(j,true)]) (by simp),e,index_normal]

end SquarePeg.Axial
