import SquarePeg.ActionAngle
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Retaining the marks responsible for a steep change

The marks and cutoff can vary with the approximant. A lower bound on
the total drop forces a set of positive measure in the projection of
their joint limit set. No uniform separation in parameter is assumed.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set Filter Topology MeasureTheory
open scoped NNReal

variable {a b : ℝ} {q : ℝ≥0} {A : AngularLimit a b}
variable {X : Type*} [MetricSpace X]

structure Witnesses (A : AngularLimit a b) (q : ℝ≥0) (X : Type*) [MetricSpace X] where
  body : Set X
  compact : IsCompact body
  test : ℕ → ℝ → X → Prop
  between : ∀ n : ℕ, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
    (q : ℝ)*(y-x) < A.seq n x - A.seq n y →
    ∃ r ∈ Icc x y, ∃ z ∈ body, test n r z

namespace Witnesses
variable (W : Witnesses A q X)

def kept (r : ℝ) (z : X) :=
  ∃ (n : ℕ → ℕ) (s : ℕ → ℝ) (p : ℕ → X), Tendsto n atTop atTop ∧
    Tendsto s atTop (𝓝 r) ∧ Tendsto p atTop (𝓝 z) ∧ ∀ i, W.test (n i) (s i) (p i)

def radii := {r : ℝ | ∃ z ∈ W.body, W.kept r z}

theorem slow : A.Slow q W.radii := by
  intro x hx xb nf
  by_contra no
  let d (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have dp (k : ℕ) : 0 < d k := by unfold d; positivity
  have sel (k : ℕ) : ∃ n ≥ k, ∃ s ∈ Icc x (x + d k), ∃ z ∈ W.body, W.test n s z := by
    let y := min (x+d k) b
    have xy : x < y := lt_min (lt_add_of_pos_right x (dp k)) xb
    have hy : y ∈ Icc a b := ⟨hx.1.trans xy.le,min_le_right _ _⟩
    have f : ¬ ∀ᶠ n in atTop, A.seq n x - A.seq n y ≤ (q : ℝ)*(y-x) :=
      fun e => no ⟨y,hy,xy,e⟩
    obtain ⟨n,hn,c⟩ := frequently_atTop.mp (not_eventually.mp f) k
    obtain ⟨s,hs,z,hz,p⟩ := W.between n x hx y hy xy (lt_of_not_ge c)
    exact ⟨n,hn,s,⟨hs.1,hs.2.trans (min_le_left _ _)⟩,z,hz,p⟩
  choose n hn s hs z hz p using sel
  obtain ⟨v,hv,φ,m,l⟩ := W.compact.tendsto_subseq hz
  have ts : Tendsto s atTop (𝓝 x) := by
    have tt : Tendsto (fun k => x + d k) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at tt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tt
      (fun i => (hs i).1) (fun i => (hs i).2)
  have tn : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  exact nf ⟨v,hv,n ∘ φ,s ∘ φ,z ∘ φ,tn.comp m.tendsto_atTop,ts.comp m.tendsto_atTop,l,
    fun i => p (φ i)⟩

theorem positive (ab : a ≤ b) {δ : ℝ}
    (fall : ∀ᶠ n in atTop, A.seq n b + δ ≤ A.seq n a)
    (d : (q : ℝ)*(b-a) < δ) : 0 < volume (W.radii ∩ Icc a b) :=
  A.measure ab W.slow fall d

end Witnesses
end SquarePeg.PegScale
