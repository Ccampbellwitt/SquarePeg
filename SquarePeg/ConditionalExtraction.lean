import SquarePeg.SubsequenceExtraction
import Mathlib

/-!
# Conditional noncollapse after compactness extraction

A bounded family of square parameters with a common positive lower bound
on squared side length has a convergent subsequence with nonzero limiting
side vector. The lower bound is an explicit hypothesis, not a theorem about
all Jordan curves.
-/

namespace SquarePeg

/-- Compactness and a fixed positive side-length bound yield a
nondegenerate subsequential limit. -/
theorem parameterBox_nondegenerate_subsequence
    (s : ℕ → Parameters) (A B U V δ : ℝ)
    (hbox : ∀ n, s n ∈ parameterBox A B U V)
    (hδ : 0 < δ)
    (hbound : ∀ n, δ ≤ sideSq (s n).2.1 (s n).2.2) :
    ∃ p ∈ parameterBox A B U V,
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Filter.Tendsto (s ∘ k) Filter.atTop (nhds p) ∧
        (p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) := by
  obtain ⟨p, hp, k, hk, hlim⟩ :=
    parameterBox_subsequence s A B U V hbox
  refine ⟨p, hp, k, hk, hlim, ?_⟩
  apply eventual_side_bound_at_limit (s ∘ k) p hlim δ hδ
  filter_upwards [] with n
  exact hbound (k n)

/-- Coordinate bounds provide a concrete sufficient condition for
extracting a nondegenerate square-parameter limit. -/
theorem bounded_nondegenerate_subsequence
    (s : ℕ → Parameters) (A B U V δ : ℝ)
    (ha : ∀ n, |(s n).1.1| ≤ A)
    (hb : ∀ n, |(s n).1.2| ≤ B)
    (hu : ∀ n, |(s n).2.1| ≤ U)
    (hv : ∀ n, |(s n).2.2| ≤ V)
    (hδ : 0 < δ)
    (hbound : ∀ n, δ ≤ sideSq (s n).2.1 (s n).2.2) :
    ∃ p ∈ parameterBox A B U V,
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Filter.Tendsto (s ∘ k) Filter.atTop (nhds p) ∧
        (p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) := by
  apply parameterBox_nondegenerate_subsequence s A B U V δ
  · intro n
    exact mem_parameterBox_of_abs_le (s n) A B U V
      (ha n) (hb n) (hu n) (hv n)
  · exact hδ
  · exact hbound

end SquarePeg
