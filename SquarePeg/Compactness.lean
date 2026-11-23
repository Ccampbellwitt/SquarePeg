import SquarePeg.Noncollapse
import Mathlib

/-!
# Closedness of quantitatively nondegenerate square parameters

For any fixed positive lower bound δ on squared side length,
the set of side vectors satisfying that bound is closed.
Consequently, limits taken *within that set* cannot collapse.

This is a topological ingredient, not a proof that arbitrary
Jordan-curve approximations supply such a uniform bound.
-/

namespace SquarePeg

/-- Squared side length varies continuously with the side vector. -/
theorem continuous_sideSq_pair :
    Continuous (fun p : ℝ × ℝ => sideSq p.1 p.2) := by
  dsimp [sideSq]
  fun_prop

/-- Side vectors with a fixed squared-length lower bound form a closed set. -/
theorem isClosed_sideSq_ge (δ : ℝ) :
    IsClosed {p : ℝ × ℝ | δ ≤ sideSq p.1 p.2} := by
  exact (isClosed_Ici : IsClosed (Set.Ici δ)).preimage continuous_sideSq_pair

/-- A fixed positive squared-length lower bound excludes the zero side vector. -/
theorem zero_not_mem_sideSq_ge (δ : ℝ) (hδ : 0 < δ) :
    (0, 0) ∉ ({p : ℝ × ℝ | δ ≤ sideSq p.1 p.2} : Set (ℝ × ℝ)) := by
  simp only [Set.mem_setOf_eq, not_le]
  unfold sideSq
  norm_num
  exact hδ

end SquarePeg
