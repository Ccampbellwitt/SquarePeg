import SquarePeg.BundledBridge
import Mathlib

/-!
# Collapse diagnostics and subsequence transfer

These lemmas isolate what a collapsing sequence of squares actually does:
all four vertices converge to the same point when the base converges and
the side vector converges to zero. Subsequence selection preserves square
incidence and positive lower bounds. No extraction theorem or global
noncollapse assertion is hidden in these statements.
-/

namespace SquarePeg

/-- At zero side vector, every corner is the base point. -/
theorem corners_at_zero_side (a b : ℝ) :
    corner0 ((a, b), (0, 0)) = (a, b) ∧
    corner1 ((a, b), (0, 0)) = (a, b) ∧
    corner2 ((a, b), (0, 0)) = (a, b) ∧
    corner3 ((a, b), (0, 0)) = (a, b) := by
  simp [corner0, corner1, corner2, corner3]

/-- Convergent square parameters with zero limiting side vector
force all four corner sequences to converge to the same point. -/
theorem all_corners_coalesce_at_zero_side
    (s : ℕ → Parameters) (a b : ℝ)
    (hs : Filter.Tendsto s Filter.atTop (nhds ((a, b), (0, 0)))) :
    (∀ i : Fin 4, Filter.Tendsto
      (fun n => if i.val = 0 then corner0 (s n)
        else if i.val = 1 then corner1 (s n)
        else if i.val = 2 then corner2 (s n)
        else corner3 (s n))
      Filter.atTop (nhds (a, b))) := by
  intro i
  have hc := corners_tendsto s ((a, b), (0, 0)) hs
  have hzero := corners_at_zero_side a b
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
    have hlt := i.isLt
    omega
  rcases hi with h | h | h | h
  · simp [h, hzero.1] at *
    simpa [corner0] using hc.1
  · have hne : i.val ≠ 0 := by omega
    simp [hne, h, hzero.2.1]
    simpa [corner1] using hc.2.1
  · have hne0 : i.val ≠ 0 := by omega
    have hne1 : i.val ≠ 1 := by omega
    simp [hne0, hne1, h, hzero.2.2.1]
    simpa [corner2] using hc.2.2.1
  · have hne0 : i.val ≠ 0 := by omega
    have hne1 : i.val ≠ 1 := by omega
    have hne2 : i.val ≠ 2 := by omega
    simp [hne0, hne1, hne2, hzero.2.2.2]
    simpa [corner3] using hc.2.2.2

/-- A subsequence preserves exact square-vertex incidence. -/
theorem subsequence_preserves_corner_incidence
    {T : Type*} (γn : ℕ → T → ℝ × ℝ)
    (s : ℕ → Parameters) (t : ℕ → T)
    (k : ℕ → ℕ)
    (h : ∀ n, corner0 (s n) = γn n (t n)) :
    ∀ n, corner0 (s (k n)) = γn (k n) (t (k n)) := by
  intro n
  exact h (k n)

/-- A subsequence preserves a uniform squared-side-length bound. -/
theorem subsequence_preserves_side_bound
    (s : ℕ → Parameters) (k : ℕ → ℕ)
    (δ : ℝ)
    (h : ∀ n, δ ≤ sideSq (s n).2.1 (s n).2.2) :
    ∀ n, δ ≤ sideSq (s (k n)).2.1 (s (k n)).2.2 := by
  intro n
  exact h (k n)

end SquarePeg
