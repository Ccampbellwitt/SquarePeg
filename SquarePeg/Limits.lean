import SquarePeg.Compactness
import Mathlib

/-!
# Nondegeneracy of limits of square side vectors

If a sequence of square side vectors converges and all squared side lengths
have the same positive lower bound, the limiting vector remains nonzero.

The existence of a uniform positive lower bound for inscribed squares
on arbitrary approximating Jordan curves is not established here.
-/

namespace SquarePeg

/-- A convergent sequence of uniformly nondegenerate side vectors has a
nondegenerate limit. -/
theorem sideSq_lower_bound_of_tendsto
    (s : ℕ → ℝ × ℝ) (p : ℝ × ℝ) (δ : ℝ)
    (hs : Filter.Tendsto s Filter.atTop (nhds p))
    (hbound : ∀ n, δ ≤ sideSq (s n).1 (s n).2) :
    δ ≤ sideSq p.1 p.2 := by
  have hclosed := isClosed_sideSq_ge δ
  have heventually :
      ∀ᶠ n in Filter.atTop, s n ∈
        ({q : ℝ × ℝ | δ ≤ sideSq q.1 q.2} : Set (ℝ × ℝ)) :=
    Filter.Eventually.of_forall hbound
  exact hclosed.mem_of_tendsto hs heventually

/-- The limit of uniformly positive-side-length squares cannot collapse. -/
theorem sideSq_pos_of_tendsto_lower_bound
    (s : ℕ → ℝ × ℝ) (p : ℝ × ℝ) (δ : ℝ)
    (hs : Filter.Tendsto s Filter.atTop (nhds p))
    (hδ : 0 < δ)
    (hbound : ∀ n, δ ≤ sideSq (s n).1 (s n).2) :
    p.1 ≠ 0 ∨ p.2 ≠ 0 := by
  apply (sideSq_pos_iff p.1 p.2).mp
  have h := sideSq_lower_bound_of_tendsto s p δ hs hbound
  linarith

end SquarePeg
