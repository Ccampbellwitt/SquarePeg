import SquarePeg.ActionCritical
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Pinning a critical value while modifying the inner motion

If all possible contacts during a change have values in one fixed
set with empty interior, continuity pins the level. A strict pointwise
comparison after the change now yields strict separation before it.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set
universe u v
variable {I : Type v} {F : Sweep.{u} I}
variable (D : Detector F)

def Thin (S : Set ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ¬ Icc a b ⊆ S

theorem Thin.constant {S : Set ℝ} (e : Thin S)
    {f : ℝ → ℝ} {a b : ℝ} (l : a ≤ b)
    (c : ContinuousOn f (Icc a b)) (p : MapsTo f (Icc a b) S) : f a = f b := by
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · exact False.elim (e _ _ h ((intermediate_value_Icc l c).trans p.image_subset))
  · exact h
  · exact False.elim (e _ _ h ((intermediate_value_Icc' l c).trans p.image_subset))

structure Inner (D : Detector F) where
  path : ℝ → I
  time : ℝ
  pos : 0 < time
  short : ∀ x ∈ Icc 0 time, ∀ y ∈ Icc 0 time, F.cost (path x) (path y) ≤ |x-y|
  contact : ℝ → ℝ → Prop
  clear : ∀ t ∈ Icc 0 time, ∀ s, ¬ contact t s → ∃ ε : ℝ, 0 < ε ∧
    ∀ a b, s - ε < a → b < s + ε → ∀ h : a ≤ b,
      Function.Surjective ((F.sys (path t)).down h)
  values : Set ℝ
  thin : Thin values
  unchanged : ∀ t ∈ Icc 0 time, ∀ s, D.start + 3 * D.width / 4 ≤ s →
    s ≤ D.top + D.width / 4 → contact t s → s ∈ values

variable {D} (B : Inner D)

theorem Inner.cont : ContinuousOn (fun t => D.level (B.path t)) (Icc 0 B.time) := by
  apply Metric.continuousOn_iff.mpr
  intro x hx ε h
  refine ⟨ε,h,?_⟩
  intro y hy l
  rw [Real.dist_eq] at l ⊢
  exact lt_of_le_of_lt (D.stable _ _ (B.short _ hy _ hx)
    (by rw [abs_sub_comm]; exact B.short _ hx _ hy)) l

theorem Inner.pin : D.level (B.path 0) = D.level (B.path B.time) := by
  apply B.thin.constant B.pos.le B.cont
  intro t ht
  exact B.unchanged t ht _ (D.window _).1 (D.window _).2
    (D.critical _ (B.contact t) (B.clear _ ht))

theorem Inner.separate (i : I) {δ : ℝ}
    (h : F.cost (B.path B.time) i ≤ -δ) :
    D.level (B.path 0) + δ ≤ D.level i := by
  rw [B.pin]
  exact D.strict _ _ h

theorem Inner.separate' (i : I) {δ : ℝ}
    (h : F.cost i (B.path B.time) ≤ -δ) :
    D.level i + δ ≤ D.level (B.path 0) := by
  rw [B.pin]
  exact D.strict _ _ h

end SquarePeg.PegScale
