import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! # Global ordered flow for a bounded time-dependent velocity

The signed shift z plays the role of time. The initial condition y labels
the cut and the solution gives its second outer mark. We differentiate
in z only. Strict order in y follows from uniqueness of trajectories.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Filter Topology
open scoped NNReal

variable {v : ℝ → ℝ → ℝ} {K : ℝ≥0}

private theorem shift_solution_on (cv : Continuous (Function.uncurry v))
    (bv : ∀ z t, v z t ∈ Icc 0 1) (lip : ∀ z, LipschitzWith K (v z))
    (y R : ℝ) (rp : 0 < R) :
    ∃ f : ℝ → ℝ, f 0 = y ∧ ∀ z ∈ Ioo (-R) R, HasDerivAt f (v z (f z)) z := by
  have h : IsPicardLindelof v (-R) 0 R y K R 1 := by
    refine ⟨⟨neg_nonpos.mpr rp.le,rp.le⟩,rp.le,fun z _ => (lip z).lipschitzOnWith,
      ?_,?_,by simp⟩
    · intro t _
      exact (cv.comp (continuous_id.prodMk (continuous_const (y := t)))).continuousOn
    intro z _ t _
    rw [Real.norm_eq_abs,abs_of_nonneg (bv z t).1]
    exact (bv z t).2
  obtain ⟨f,init,der⟩ := h.exists_forall_hasDerivWithinAt_Icc_eq y
  exact ⟨f,init,fun z hz => (der z (Ioo_subset_Icc_self hz)).hasDerivAt
    (Icc_mem_nhds hz.1 hz.2)⟩

/-- Local solutions on overlapping intervals agree. Consequently evaluating
each time in a different interval still gives a single global trajectory. -/
private theorem shift_solution (cv : Continuous (Function.uncurry v))
    (bv : ∀ z t, v z t ∈ Icc 0 1) (lip : ∀ z, LipschitzWith K (v z))
    (y : ℝ) : ∃ f : ℝ → ℝ, f 0 = y ∧ ∀ z, HasDerivAt f (v z (f z)) z := by
  let R : ℝ → ℝ := fun z => |z| + 1
  have pos (z : ℝ) : 0 < R z := by unfold R; positivity
  have lt (z : ℝ) : |z| < R z := lt_add_one _
  choose f init der using fun z => shift_solution_on cv bv lip y (R z) (pos z)
  refine ⟨fun z => f z z,init 0,?_⟩
  intro z
  apply (der z z (abs_lt.mp (lt z))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp (lt z)).1 (abs_lt.mp (lt z)).2] with w hw
  let r := min (R w) (R z)
  have rp : 0 < r := lt_min (pos w) (pos z)
  have h₀ : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr rp,rp⟩
  have sub (a : ℝ) (ra : r ≤ R a) : Ioo (-r) r ⊆ Ioo (-R a) (R a) :=
    Ioo_subset_Ioo (neg_le_neg ra) ra
  have eq : EqOn (f w) (f z) (Ioo (-r) r) :=
    ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) (v := v)
      (fun u _ => (lip u).lipschitzOnWith) h₀
      (fun u hu => ⟨der w u (sub w (min_le_left _ _) hu),trivial⟩)
      (fun u hu => ⟨der z u (sub z (min_le_right _ _) hu),trivial⟩)
      ((init w).trans (init z).symm)
  exact eq (abs_lt.mp (lt_min (lt w) (abs_lt.mpr hw)))

private theorem shift_forward (lip : ∀ z, LipschitzWith K (v z)) {f g : ℝ → ℝ}
    (df : ∀ z, HasDerivAt f (v z (f z)) z) (dg : ∀ z, HasDerivAt g (v z (g z)) z)
    {z : ℝ} (hz : 0 ≤ z) :
    dist (f z) (g z) ≤ dist (f 0) (g 0) * Real.exp (K * (z-0)) :=
  dist_le_of_trajectories_ODE (f := f) (g := g) (a := 0) (b := z) lip
    (HasDerivAt.continuousOn fun u _ => df u)
    (fun u _ => (df u).hasDerivWithinAt)
    (HasDerivAt.continuousOn fun u _ => dg u)
    (fun u _ => (dg u).hasDerivWithinAt)
    le_rfl z ⟨hz,le_rfl⟩

private theorem shift_reverse {f : ℝ → ℝ} (df : ∀ z, HasDerivAt f (v z (f z)) z)
    (z : ℝ) : HasDerivAt (fun u => f (-u)) (-v (-z) (f (-z))) z := by
  simpa only [Function.comp_def,mul_neg,mul_one] using
    (df (-z)).comp z (hasDerivAt_id' z).neg

theorem shift_flow_bound (lip : ∀ z, LipschitzWith K (v z)) {f g : ℝ → ℝ}
    (df : ∀ z, HasDerivAt f (v z (f z)) z) (dg : ∀ z, HasDerivAt g (v z (g z)) z)
    (z : ℝ) : dist (f z) (g z) ≤ dist (f 0) (g 0) * Real.exp (K * |z|) := by
  rcases le_total 0 z with p|n
  · simpa only [abs_of_nonneg p, sub_zero] using shift_forward lip df dg p
  have l : ∀ u, LipschitzWith K (fun t => -v (-u) t) := fun u => (lip (-u)).neg
  simpa only [neg_neg,neg_zero,sub_zero,abs_of_nonpos n] using
    shift_forward (v := fun u t => -v (-u) t) l (shift_reverse df) (shift_reverse dg)
      (neg_nonneg.mpr n)

private theorem shift_joint_cont (lip : ∀ z, LipschitzWith K (v z))
    {t : ℝ → ℝ → ℝ} (init : ∀ y, t y 0 = y)
    (der : ∀ y z, HasDerivAt (t y) (v z (t y z)) z) :
    Continuous (Function.uncurry t) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  have ca : Continuous (t a) := continuous_iff_continuousAt.mpr fun z =>
    (der a z).continuousAt
  let B (p : ℝ × ℝ) := dist p.1 a * Real.exp (K * |p.2|) + dist (t a p.2) (t a b)
  have cb : Continuous B := by unfold B; fun_prop
  have lim : Tendsto B (𝓝 (a,b)) (𝓝 0) := by
    have e : B (a,b) = 0 := by simp [B]
    exact e ▸ (cb.tendsto (a,b))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ lim
  intro p
  apply (dist_triangle (t p.1 p.2) (t a p.2) (t a b)).trans
  have d := shift_flow_bound lip (der p.1) (der a) p.2
  rw [init,init] at d
  exact add_le_add_right d _

private theorem shift_strict (lip : ∀ z, LipschitzWith K (v z))
    {t : ℝ → ℝ → ℝ} (init : ∀ y, t y 0 = y)
    (der : ∀ y z, HasDerivAt (t y) (v z (t y z)) z)
    (z : ℝ) : StrictMono (fun y => t y z) := by
  intro a b lt
  have cs (y : ℝ) : ContinuousOn (t y) univ :=
    HasDerivAt.continuousOn (fun u _ => der y u)
  by_contra! n
  have i : t a 0 ≤ t b 0 := by rw [init,init]; exact lt.le
  obtain ⟨u,_,eq⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ 0) (mem_univ z)
    (cs a) (cs b) i n
  have same : t a = t b :=
    ODE_solution_unique_univ (s := fun _ => univ) (v := v)
      (fun r => (lip r).lipschitzOnWith) (fun r => ⟨der a r,trivial⟩)
      (fun r => ⟨der b r,trivial⟩) eq
  exact lt.ne ((init a).symm.trans ((congrFun same 0).trans (init b)))

/-- A globally defined, jointly continuous flow of second outer marks.
Strict monotonicity in the starting mark requires no derivative in it. -/
theorem exists_shift_flow (cv : Continuous (Function.uncurry v))
    (bv : ∀ z t, v z t ∈ Icc 0 1) (lip : ∀ z, LipschitzWith K (v z)) :
    ∃ t : ℝ → ℝ → ℝ, Continuous (Function.uncurry t) ∧
      (∀ z, StrictMono (fun y => t y z)) ∧ (∀ y, t y 0 = y) ∧
      ∀ y z, HasDerivAt (t y) (v z (t y z)) z := by
  choose t init der using shift_solution cv bv lip
  exact ⟨t,shift_joint_cont lip init der,shift_strict lip init der,init,der⟩

end SquarePeg.ArcReturn.PairedDepths
end
