import SquarePeg.Limits
import Mathlib

/-!
# Batch: vertex convergence, closed-curve membership, and square limit bridge

These results combine the next several elementary formalization stages.
They establish a *conditional* compactness passage: convergent square
parameters, closed limiting curve, and a uniform positive side-length
bound yield a noncollapsed inscribed square in the limit.

They do NOT establish existence of the required approximating squares
or a uniform lower bound for arbitrary Jordan curves.
-/

namespace SquarePeg

/-- Encode the four parameters of a square as nested real pairs. -/
abbrev Parameters := (ℝ × ℝ) × (ℝ × ℝ)

/-- The four vertices, represented in the standard product topology. -/
def corner0 (p : Parameters) : ℝ × ℝ := (p.1.1, p.1.2)
def corner1 (p : Parameters) : ℝ × ℝ :=
  (p.1.1 + p.2.1, p.1.2 + p.2.2)
def corner2 (p : Parameters) : ℝ × ℝ :=
  (p.1.1 + p.2.1 - p.2.2, p.1.2 + p.2.2 + p.2.1)
def corner3 (p : Parameters) : ℝ × ℝ :=
  (p.1.1 - p.2.2, p.1.2 + p.2.1)

/-- Every vertex depends continuously on the square parameters. -/
theorem continuous_corner0 : Continuous corner0 := by
  unfold corner0
  fun_prop

theorem continuous_corner1 : Continuous corner1 := by
  unfold corner1
  fun_prop

theorem continuous_corner2 : Continuous corner2 := by
  unfold corner2
  fun_prop

theorem continuous_corner3 : Continuous corner3 := by
  unfold corner3
  fun_prop

/-- Convergence of square parameters implies convergence of every vertex. -/
theorem corners_tendsto (s : ℕ → Parameters) (p : Parameters)
    (hs : Filter.Tendsto s Filter.atTop (nhds p)) :
    (Filter.Tendsto (fun n => corner0 (s n)) Filter.atTop (nhds (corner0 p))) ∧
    (Filter.Tendsto (fun n => corner1 (s n)) Filter.atTop (nhds (corner1 p))) ∧
    (Filter.Tendsto (fun n => corner2 (s n)) Filter.atTop (nhds (corner2 p))) ∧
    (Filter.Tendsto (fun n => corner3 (s n)) Filter.atTop (nhds (corner3 p))) := by
  exact ⟨continuous_corner0.tendsto p |>.comp hs,
    continuous_corner1.tendsto p |>.comp hs,
    continuous_corner2.tendsto p |>.comp hs,
    continuous_corner3.tendsto p |>.comp hs⟩

/-- A closed curve retains a limit of points lying on it. -/
theorem closed_curve_mem_of_tendsto
    (C : Set (ℝ × ℝ)) (hC : IsClosed C)
    (s : ℕ → ℝ × ℝ) (p : ℝ × ℝ)
    (hs : Filter.Tendsto s Filter.atTop (nhds p))
    (hmem : ∀ n, s n ∈ C) : p ∈ C := by
  exact hC.mem_of_tendsto hs (Filter.Eventually.of_forall hmem)

/-- A convergent sequence of parametrized squares on a fixed closed curve,
with a uniform positive lower bound on squared side length, yields a
nondegenerate parametrized square whose four vertices lie on that curve. -/
theorem noncollapsed_square_limit
    (C : Set (ℝ × ℝ)) (hC : IsClosed C)
    (s : ℕ → Parameters) (p : Parameters)
    (hs : Filter.Tendsto s Filter.atTop (nhds p))
    (hmem : ∀ n, corner0 (s n) ∈ C ∧ corner1 (s n) ∈ C ∧
      corner2 (s n) ∈ C ∧ corner3 (s n) ∈ C)
    (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ n, δ ≤ sideSq (s n).2.1 (s n).2.2) :
    corner0 p ∈ C ∧ corner1 p ∈ C ∧
    corner2 p ∈ C ∧ corner3 p ∈ C ∧
    (p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := corners_tendsto s p hs
  have hside : Filter.Tendsto (fun n => (s n).2) Filter.atTop (nhds p.2) :=
    (continuous_snd.tendsto p).comp hs
  exact ⟨closed_curve_mem_of_tendsto C hC _ _ h0 (fun n => (hmem n).1),
    closed_curve_mem_of_tendsto C hC _ _ h1 (fun n => (hmem n).2.1),
    closed_curve_mem_of_tendsto C hC _ _ h2 (fun n => (hmem n).2.2.1),
    closed_curve_mem_of_tendsto C hC _ _ h3 (fun n => (hmem n).2.2.2),
    sideSq_pos_of_tendsto_lower_bound (fun n => (s n).2) p.2 δ
      hside hδ hbound⟩

end SquarePeg
