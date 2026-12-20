import SquarePeg.NestedClamp

/-! Keep precisely the original edge whenever the companion is off the curve and the base is on the wall. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Metric
variable {j : Test} {p q v : Plane}

def bottom (p q : Plane) : Set Plane := range (Path.segment p q)

def depth (j : Test) (a : Sectors γ) (p q v : Plane) :=
  infDist v (bottom p q) * |a.ρ (companion j γ v)|

def bend (j : Test) (a : Sectors γ) (p q : Plane) (e : ℝ) (v : Plane) : Plane :=
  (v.1 + e * depth j a p q v, v.2 + e * depth j a p q v)

theorem bend_cont (h : Calibrated a) (j : Test) (p q : Plane) (e : ℝ) :
    Continuous (bend j a p q e) := by
  have c : Continuous (depth j a p q) :=
    (continuous_infDist_pt _).mul (a.cr.comp (j.continuous h.cont).2.2.2).abs
  exact (continuous_fst.add (continuous_const.mul c)).prodMk
    (continuous_snd.add (continuous_const.mul c))

theorem bend_mem (a : Sectors γ) (j : Test) (p q : Plane) (e : ℝ) (m : v ∈ band 1) :
    bend j a p q e v ∈ band 1 := by
  simpa [bend,band] using m

theorem bend_eq (a : Sectors γ) (e : ℝ)
    (h : v ∈ bottom p q ∨ companion j γ v ∈ range γ) :
    bend j a p q e v = v := by
  rcases h with h|h
  · simp [bend,depth,infDist_zero_of_mem h]
  simp [bend,depth,(a.boundary _).mpr h]

theorem bend_depth (g : e = 1 ∨ e = -1) (j : Test) (a : Sectors γ) (p q v : Plane)
    (d : ℝ) : e * (base j (bend j a p q e v) - d) =
      e * (base j v - d) + depth j a p q v := by
  unfold base bend
  split <;> rcases g with rfl|rfl <;> ring

theorem depth_pos (j : Test) (a : Sectors γ) (p q v : Plane) : 0 ≤ depth j a p q v :=
  mul_nonneg infDist_nonneg (abs_nonneg _)

end SquarePeg.Nested
