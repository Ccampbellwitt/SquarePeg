import SquarePeg.PairedDepthsChartWeight

/-! # Uniformly Lipschitz velocity approximation for a moving share -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped NNReal

/-- Infimum of cones supported at points of the compact test region. -/
private theorem cone_approx {X : Type*} [MetricSpace X] {S : Set X}
    (hs : IsCompact S) (ne : S.Nonempty) {ε : ℝ} (ep : 0 < ε)
    {f : X → ℝ} (cf : Continuous f) (hf : ∀ x, f x ∈ Icc 0 1) :
    ∃ (g : X → ℝ) (K : ℝ≥0), LipschitzWith K g ∧ (∀ x, g x ∈ Icc 0 1) ∧
      ∀ x ∈ S, |g x - f x| ≤ ε := by
  haveI : Nonempty S := ne.to_subtype
  obtain ⟨δ, dp, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous cf.continuousOn) ε ep
  let K : ℝ≥0 := ⟨1 / δ, by positivity⟩
  let C (x : X) (y : S) := f y + (K : ℝ) * dist x y
  let g (x : X) := ⨅ y : S, C x y
  have pos (x : X) (y : S) : 0 ≤ C x y :=
    add_nonneg (hf y).1 (mul_nonneg K.coe_nonneg dist_nonneg)
  have bd (x : X) : BddBelow (range (C x)) := by
    exact ⟨0, by rintro _ ⟨y,rfl⟩; exact pos x y⟩
  have one (x z : X) : g x - g z ≤ (K : ℝ) * dist x z := by
    rw [sub_le_comm]
    apply le_ciInf
    intro y
    have h : g x ≤ C x y := ciInf_le (bd x) y
    unfold C at *
    linarith only [h, mul_le_mul_of_nonneg_left (dist_triangle x z (y : X)) K.coe_nonneg]
  have lip : LipschitzWith K g := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x z
    rw [Real.dist_eq, abs_le]
    have h := one z x
    rw [dist_comm z] at h
    exact ⟨by linarith only [h], one x z⟩
  refine ⟨_, K, lip.const_min 1, fun x => ⟨le_min zero_le_one
    (le_ciInf (pos x)), min_le_left _ _⟩, ?_⟩
  intro x hx
  have up : g x ≤ f x := by
    simpa [C] using (ciInf_le (bd x) (⟨x,hx⟩ : S))
  rw [min_eq_right (up.trans (hf x).2), abs_le]
  refine ⟨?_, by linarith only [ep, up]⟩
  rw [le_sub_iff_add_le]
  apply le_ciInf
  intro y
  unfold C
  rcases lt_or_ge (dist x (y : X)) δ with h|h
  · have h' := hδ x hx y y.property h
    rw [Real.dist_eq, abs_lt] at h'
    linarith only [h'.2, mul_nonneg K.coe_nonneg (dist_nonneg (x := x) (y := (y : X)))]
  · have hh : 1 ≤ (K : ℝ) * dist x (y : X) := by
      change 1 ≤ 1 / δ * _
      rw [one_div, inv_mul_eq_div]
      exact (one_le_div dp).mpr h
    linarith only [hh, ep, (hf x).2, (hf y).1]

/-- Approximate a continuous share on the central strip, freezing the velocity
at opposite ends. The time Lipschitz bound is uniform in the shift. -/
theorem exists_velocity {T ε : ℝ} {f : ℝ × ℝ → ℝ}
    (tp : 0 < T) (ep : 0 < ε) (cf : Continuous f) (hf : ∀ x, f x ∈ Icc 0 1) :
    ∃ (v : ℝ → ℝ → ℝ) (K : ℝ≥0), Continuous (Function.uncurry v) ∧
      (∀ z t, v z t ∈ Icc 0 1) ∧ (∀ z, LipschitzWith K (v z)) ∧
      (∀ z t, z ≤ -(2*T) → v z t = 1) ∧ (∀ z t, 2*T ≤ z → v z t = 0) ∧
      ∀ s ∈ Icc 0 (2*T), ∀ t ∈ Icc 0 (2*T), |t-s| ≤ T → |v (t-s) t - f (s,t)| ≤ ε := by
  have ne : (Icc 0 (2*T)).Nonempty := nonempty_Icc.mpr (by positivity)
  obtain ⟨g,K,lip,rng,app⟩ := cone_approx (isCompact_Icc.prod isCompact_Icc) (ne.prod ne) ep cf hf
  let l (z : ℝ) := min 1 ((-T-z)/T)
  let u (z : ℝ) := max 0 ((2*T-z)/T)
  let v (z t : ℝ) := min (u z) (max (l z) (g (t-z,t)))
  refine ⟨v,K,?_,?_,?_,?_,?_,?_⟩
  · have cg := lip.continuous
    unfold Function.uncurry v u l
    fun_prop
  · intro z t
    exact ⟨le_min (le_max_left _ _) (le_max_of_le_right (rng _).1),
      min_le_of_right_le (max_le (min_le_left _ _) (rng _).2)⟩
  · intro z
    have h : LipschitzWith K (fun t => g (t-z,t)) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro a b
      simpa [Prod.dist_eq, dist_sub_right] using lip.dist_le_mul (a-z,a) (b-z,b)
    exact (h.const_max _).const_min _
  · intro z t hz
    have hl : l z = 1 := min_eq_left ((le_div_iff₀ tp).mpr (by linarith))
    have hu : 1 ≤ u z := le_max_of_le_right ((le_div_iff₀ tp).mpr (by linarith))
    unfold v
    rw [hl, max_eq_left (rng _).2, min_eq_right hu]
  · intro z t hz
    have hu : u z = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) tp.le)
    unfold v
    rw [hu, min_eq_left (le_max_of_le_right (rng _).1)]
  · intro s hs t ht h
    obtain ⟨a,b⟩ := abs_le.mp h
    have hl : l (t-s) ≤ 0 :=
      min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) tp.le)
    have hu : 1 ≤ u (t-s) := le_max_of_le_right ((le_div_iff₀ tp).mpr (by linarith))
    unfold v
    rw [sub_sub_cancel, max_eq_right (hl.trans (rng _).1), min_eq_right ((rng _).2.trans hu)]
    exact app (s,t) ⟨hs,ht⟩

end SquarePeg.ArcReturn.PairedDepths
