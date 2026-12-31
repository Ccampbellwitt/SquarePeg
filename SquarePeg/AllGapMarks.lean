import SquarePeg.ObserverMarker

/-! Scalar lift obstruction from two protected marks on the long
opposite arc. The geometric split-marker selection and all-gap
degree comparison are on paper. -/

namespace SquarePeg.AllGapMarks
open Filter Topology

theorem gap_bound {a c x y : ℝ}
    (ac : a < c) (cx : c < x) (xy : x < y) (ya : y < a+1) :
    0 < c-a ∧ c-a < 1-(y-x) := by
  constructor <;> linarith

theorem gap_tendsto_zero {a c x y : ℕ → ℝ} {p : ℝ}
    (order : ∀ n, a n < c n ∧ c n < x n ∧ x n < y n ∧ y n < a n+1)
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 (p+1))) :
    Tendsto (fun n => c n-a n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (1:ℝ)-(y n-x n)) atTop (𝓝 (1-(p+1-p))) :=
    tendsto_const_nhds.sub (hy.sub hx)
  have hzero : (1:ℝ)-(p+1-p)=0 := by ring
  rw [hzero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => sub_nonneg.mpr (order n).1.le)
    (fun n => (gap_bound (order n).1 (order n).2.1 (order n).2.2.1
      (order n).2.2.2).2.le)

theorem no_alternate_gap {a c x y : ℕ → ℝ} {p : ℝ}
    (order : ∀ n, a n < c n ∧ c n < x n ∧ x n < y n ∧ y n < a n+1)
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 (p+1)))
    (endgap : Tendsto (fun n => c n-a n) atTop (𝓝 1)) : False := by
  have e : (0:ℝ)=1 := tendsto_nhds_unique (gap_tendsto_zero order hx hy) endgap
  norm_num at e

end SquarePeg.AllGapMarks
