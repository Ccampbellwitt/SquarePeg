import SquarePeg.ParameterBox
import Mathlib

/-!
# Subsequences of bounded square configurations

Compactness produces a convergent subsequence of bounded square parameters.
The extracted limit may have zero side vector; no noncollapse conclusion is
claimed without an independent positive side-length estimate.
-/

namespace SquarePeg

/-- A sequence of square parameters in one compact box has a convergent
subsequence, with its limit still in that box. -/
theorem parameterBox_subsequence
    (s : ℕ → Parameters) (A B U V : ℝ)
    (hs : ∀ n, s n ∈ parameterBox A B U V) :
    ∃ p ∈ parameterBox A B U V,
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Filter.Tendsto (s ∘ k) Filter.atTop (nhds p) := by
  exact (isCompact_parameterBox A B U V).isSeqCompact s hs

/-- Coordinate bounds give a convergent subsequence of square parameters. -/
theorem bounded_parameters_subsequence
    (s : ℕ → Parameters) (A B U V : ℝ)
    (ha : ∀ n, |(s n).1.1| ≤ A)
    (hb : ∀ n, |(s n).1.2| ≤ B)
    (hu : ∀ n, |(s n).2.1| ≤ U)
    (hv : ∀ n, |(s n).2.2| ≤ V) :
    ∃ p ∈ parameterBox A B U V,
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Filter.Tendsto (s ∘ k) Filter.atTop (nhds p) := by
  apply parameterBox_subsequence s A B U V
  intro n
  exact mem_parameterBox_of_abs_le (s n) A B U V
    (ha n) (hb n) (hu n) (hv n)

end SquarePeg
