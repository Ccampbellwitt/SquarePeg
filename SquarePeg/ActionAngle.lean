import SquarePeg.ActionCoverage
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A drop at moving radius picks out nonzero angles

The lower rate bound is only required near points where the limiting
geometric test fails. It may hold only for sufficiently late members
of the sequence, depending on the point. No rate of convergence of
the actions is needed.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set MeasureTheory Filter Topology
open scoped NNReal

structure AngularLimit (a b : ℝ) where
  f : ℝ → ℝ
  seq : ℕ → ℝ → ℝ
  conv : ∀ x ∈ Icc a b, Tendsto (fun n => seq n x) atTop (𝓝 (f x))
  lip : ℝ≥0
  rate : ∀ n, LipschitzOnWith lip (seq n) (Icc a b)

namespace AngularLimit
variable {a b : ℝ} (A : AngularLimit a b) {q : ℝ≥0} {E : Set ℝ}

/-- A one-sided drop estimate off the set of retained parameters. -/
def Slow (q : ℝ≥0) (E : Set ℝ) :=
  ∀ x ∈ Icc a b, x < b → x ∉ E → ∃ y ∈ Icc a b, x < y ∧
    ∀ᶠ n in atTop, A.seq n x - A.seq n y ≤ q * (y-x)

def adj (q : ℝ≥0) (t : ℝ) := A.f t + q * t

theorem adj_lip (q : ℝ≥0) : LipschitzOnWith (A.lip + q) (A.adj q) (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h : dist (A.f x) (A.f y) ≤ (A.lip : ℝ) * dist x y :=
    le_of_tendsto ((A.conv x hx).dist (A.conv y hy))
      (Eventually.of_forall fun n => (A.rate n).dist_le_mul x hx y hy)
  rw [Real.dist_eq,Real.dist_eq] at h
  rw [Real.dist_eq,Real.dist_eq]
  unfold adj
  rw [add_sub_add_comm,← mul_sub,NNReal.coe_add,add_mul]
  apply le_trans (abs_add_le _ _)
  exact add_le_add h (by rw [abs_mul,abs_of_nonneg q.coe_nonneg])

theorem rises (h : A.Slow q E) : RisesOff (A.adj q) E a b := by
  intro x hx xb n
  obtain ⟨y,hy,xy,d⟩ := h x hx xb n
  have w := le_of_tendsto ((A.conv x hx).sub (A.conv y hy)) d
  refine ⟨y,hy,xy,?_⟩
  unfold adj
  linarith

theorem measure (ab : a ≤ b) (s : A.Slow q E) {δ : ℝ}
    (fall : ∀ᶠ n in atTop, A.seq n b + δ ≤ A.seq n a)
    (d : (q : ℝ)*(b-a) < δ) : 0 < volume (E ∩ Icc a b) := by
  have h : A.f b + δ ≤ A.f a := le_of_tendsto_of_tendsto
    ((A.conv b (right_mem_Icc.mpr ab)).add tendsto_const_nhds)
    (A.conv a (left_mem_Icc.mpr ab)) fall
  apply (A.rises s).positive ab (A.adj_lip q)
  unfold adj
  linarith

end AngularLimit
end SquarePeg.PegScale
