import SquarePeg.RadialOrder

/-!
# The radial test with cancellation and a terminal cutoff

The order constraints are needed only through the last retained
contact on one of the two central subarcs. The computed signed
count is for the whole initial list of isolated classes.
-/
namespace SquarePeg.RadialWord
open Axial FreeGroup Zone

variable {w v u : Reading}

theorem reduced_trim (e : reduce w = u ++ v) {x : Zone} (l : List Zone)
    (c : (l ++ [x]).Chain' (· ≠ ·)) (t : ¬ Has x v) :
    ordered w (l ++ [x]) = ordered u (l ++ [x]) := by
  rw [ordered_reduce w c,e,trim _ _ t]

theorem interlace_test (h : Alt true w) (e : reduce w = u ++ v)
    (outer : ∀ x ∈ v.map Prod.fst, x = U ∨ x = V)
    (p : Order u) (pa : ordered w [a] = 0) (pt : ordered w [t] = 0)
    (qA : ordered w [A] = 1) (qT : ordered w [T] = -1) :
    ordered w [A,T] = -1 ∧ [A,T].Sublist (w.map Prod.fst) := by
  have f := h.fresh
  have g := h.red (reduce.red (L := w))
  rw [e] at f g
  have pa' : ¬ Has a v := fun m => by simpa using outer _ m
  have pt' : ¬ Has t v := fun m => by simpa using outer _ m
  have qA' : ¬ Has A v := fun m => by simpa using outer _ m
  have qT' : ¬ Has T v := fun m => by simpa using outer _ m
  have cut {x} (s : ¬ Has x v) : ordered w [x] = ordered u [x] :=
    reduced_trim e [] (by simp) s
  rw [cut pa'] at pa
  rw [cut pt'] at pt
  rw [cut qA'] at qA
  rw [cut qT'] at qT
  have r := interlace g.take f.take p pa pt qA qT
  have k : ordered w [A,T] = -1 :=
    (reduced_trim e [A] (by simp) qT').trans r
  exact ⟨k,ordered_sublist (by omega)⟩

end SquarePeg.RadialWord
