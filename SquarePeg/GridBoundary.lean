import SquarePeg.MaskedFlux

/-! Finite-grid cancellation: a masked cell curl is an oriented
boundary-edge sum even when a cell's vertices include zeros. -/

noncomputable section
namespace SquarePeg.Grid
open Finset
open scoped unitInterval

theorem range_summation_by_parts (N : ℕ) (p q : ℕ → ℝ) :
    (∑ i ∈ range (N+1), p i * (q (i+1) - q i)) =
      p N * q (N+1) - p 0 * q 0 +
      ∑ i ∈ range N, (p i - p (i+1)) * q (i+1) := by
  induction N with
  | zero => simp <;> ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

theorem weighted_face_boundary (N : ℕ) (P u v : ℕ → ℕ → ℝ) :
    (∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
      P j k * ((v (j+1) k - v j k) - (u j (k+1) - u j k))) =
      (∑ k ∈ range (N+1),
        (P N k * v (N+1) k - P 0 k * v 0 k +
        ∑ j ∈ range N, (P j k - P (j+1) k) * v (j+1) k)) -
      ∑ j ∈ range (N+1),
        (P j N * u j (N+1) - P j 0 * u j 0 +
        ∑ k ∈ range N, (P j k - P j (k+1)) * u j (k+1)) := by
  have e (j k : ℕ) :
      P j k * ((v (j+1) k - v j k) - (u j (k+1) - u j k)) =
        P j k * (v (j+1) k - v j k) -
        P j k * (u j (k+1) - u j k) := mul_sub _ _ _
  simp_rw [e, sum_sub_distrib]
  rw [show (∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
      P j k * (v (j+1) k - v j k)) =
      ∑ k ∈ range (N+1), ∑ j ∈ range (N+1),
      P j k * (v (j+1) k - v j k) from sum_comm]
  rw [show (∑ k ∈ range (N+1), ∑ j ∈ range (N+1),
      P j k * (v (j+1) k - v j k)) =
      ∑ k ∈ range (N+1),
        (P N k * v (N+1) k - P 0 k * v 0 k +
        ∑ j ∈ range N, (P j k - P (j+1) k) * v (j+1) k) by
      apply Finset.sum_congr rfl
      intro k hk
      exact range_summation_by_parts N (fun j => P j k) (fun j => v j k)]
  rw [show (∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
      P j k * (u j (k+1) - u j k)) =
      ∑ j ∈ range (N+1),
        (P j N * u j (N+1) - P j 0 * u j 0 +
        ∑ k ∈ range N, (P j k - P j (k+1)) * u j (k+1)) by
      apply Finset.sum_congr rfl
      intro j hj
      exact range_summation_by_parts N (P j) (u j)]

end SquarePeg.Grid
end
