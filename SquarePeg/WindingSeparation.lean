import SquarePeg.SignIdentification
import Mathlib.Analysis.NormedSpace.Connected

/-! Separation by winding via pasting circle-valued maps. -/
noncomputable section
namespace SquarePeg.WindingSeparation
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart
  RhoAlphaConstruction SignIdentification C4Realization Topology

private theorem sphere_obstruction (p : ℂ) (r : ℝ) (hr : 0 < r)
    (f : ℂ → Circle) (hf : Continuous f)
    (he : ∀ x, ‖x - p‖ = r → f x = bearing (x - p)) : False := by
  obtain ⟨D⟩ := chartData_unitCircle
  apply not_exists_alpha_univ D.cont D.periodic D.inj
  refine ⟨fun z => f (p + (r : ℂ) * z),
    hf.comp (continuous_const.add (continuous_const.mul continuous_id)), ?_⟩
  intro t
  have hn : ‖(r : ℂ) * γc t‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_γc, mul_one]
  change f (p + (r : ℂ) * γc t) = _
  rw [he _ (by rw [add_sub_cancel_left]; exact hn), add_sub_cancel_left]
  apply Subtype.ext
  rw [coe_bearing (norm_pos_iff.mp (show 0 < ‖(r : ℂ) * γc t‖ by rw [hn]; exact hr)), hn]
  change (r : ℂ) * γc t / r = γc t
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

private theorem no_fill {U : Set ℂ} (hu : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {r : ℝ} (hr : 0 < r) (hs : ∀ x, ‖x - p‖ = r → x ∉ U)
    (f : ℂ → Circle) (hf : Continuous f)
    (he : ∀ x ∈ frontier U, f x = bearing (x - p)) : False := by
  classical
  refine sphere_obstruction p r hr (U.piecewise f (fun x => bearing (x - p)))
    (continuous_piecewise he hf.continuousOn ?_) (fun x hx => piecewise_eq_of_notMem _ _ _ (hs x hx))
  rw [hu.isClosed_compl.closure_eq, continuousOn_iff_continuous_restrict]
  exact continuous_bearing (continuous_subtype_val.sub continuous_const)
    (fun x => sub_ne_zero.mpr (fun h => x.2 (h.symm ▸ hp)))

private theorem split_frontier {S u v F : Set ℂ} (hs : IsOpen S)
    (hf : frontier S ⊆ F) (hu : IsOpen u) (hv : IsOpen v)
    (hc : S ⊆ u ∪ v) (hn : ¬ (S ∩ (u ∩ v)).Nonempty) :
    frontier (S ∩ u) ⊆ F := by
  rw [(hs.inter hu).frontier_eq]
  rintro x ⟨hx, hnu⟩
  apply hf
  rw [hs.frontier_eq]
  refine ⟨closure_mono inter_subset_left hx, ?_⟩
  intro hxs
  have hxv := Or.resolve_left (hc hxs) (fun h => hnu ⟨hxs,h⟩)
  obtain ⟨y, hyv, hys, hyu⟩ := mem_closure_iff.mp hx v hv hxv
  exact hn ⟨y,hys,hyu,hyv⟩

variable {γ : ℝ → ℂ} (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
  (hdich : WindingDichotomy γ)

include hcont hper hinj in
private theorem proper_extension {F : Set ℂ} (hf : IsClosed F)
    (hsub : F ⊆ range γ) {a : ℝ} (ha : γ a ∉ F) :
    ∃ f : ℂ → Circle, Continuous f ∧ ∀ x ∈ F, f x = paramPhase γ x := by
  let c := Circle.exp π * paramPhase γ (γ a)
  let z : F → Circle := fun x => paramPhase γ x / c
  have hz : Continuous z :=
    (continuousOn_iff_continuous_restrict.mp
      ((continuousOn_paramPhase_range hcont hper hinj).mono hsub)).div' continuous_const
  have hcut : ∀ x : F, (z x : ℂ) ∈ Complex.slitPlane := by
    intro x
    apply Classical.byContradiction
    intro h
    rw [Complex.mem_slitPlane_iff] at h
    push_neg at h
    have hreal : (z x : ℂ) = ((z x : ℂ).re : ℂ) := by
      apply Complex.ext <;> simp [h.2]
    have hn := Circle.norm_coe (z x)
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h.1] at hn
    have he : z x = Circle.exp π := by
      apply Subtype.ext
      rw [hreal, show (z x : ℂ).re = -1 by linarith]
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    have hp : paramPhase γ x = paramPhase γ (γ a) := by
      change paramPhase γ x / c = Circle.exp π at he
      rw [div_eq_iff_eq_mul] at he
      rw [he]
      apply Subtype.ext
      simp [c, Circle.coe_exp, Complex.exp_pi_mul_I]
    obtain ⟨t,ht⟩ := hsub x.2
    rw [← ht, paramPhase_apply hcont hper hinj, paramPhase_apply hcont hper hinj] at hp
    obtain ⟨n,hn'⟩ := Circle.exp_eq_exp.mp hp
    have ht' : t = a + n := by
      apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
      linarith
    rw [ht', periodic_int hcont hper hinj] at ht
    exact ha (by rw [ht]; exact x.2)
  let θ : C(F, ℝ) := ⟨fun x => Complex.arg (z x), continuous_iff_continuousAt.mpr
    (fun x => (Complex.continuousAt_arg (hcut x)).comp (f := fun a : F => (z a : ℂ))
      (continuous_subtype_val.comp hz).continuousAt)⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hf θ
  refine ⟨fun x => Circle.exp (g x) * c,
    (Circle.exp.continuous.comp g.continuous).mul continuous_const, ?_⟩
  intro x hx
  have hgx : g x = Complex.arg (z ⟨x,hx⟩) := ContinuousMap.ext_iff.mp hg ⟨x,hx⟩
  change Circle.exp (g x) * c = _
  rw [hgx, Circle.exp_arg]
  exact div_mul_cancel _ _

include hcont hper hinj in
private theorem far_point (p q : ℂ) :
    ∃ w : ℂ, winding γ w = 0 ∧ w ∉ range γ ∧
      (∀ t, dist (γ t) p < dist w p) ∧ (∀ t, dist (γ t) q < dist w q) := by
  obtain ⟨x,_,hx⟩ := (isCompact_range hcont hper hinj).exists_isMaxOn
    ⟨γ 0,0,rfl⟩ continuous_norm.continuousOn
  let w : ℂ := ↑(‖x‖ + 2 * ‖p‖ + 2 * ‖q‖ + 1)
  have he : ∀ t, (γ t).re < w.re := by
    intro t
    have ht : ‖γ t‖ ≤ ‖x‖ := hx ⟨t,rfl⟩
    simp only [w, Complex.ofReal_re]
    linarith [Complex.re_le_norm (γ t), norm_nonneg p, norm_nonneg q]
  refine ⟨w, winding_eq_zero_of_re_gt hcont hper he, ?_, ?_, ?_⟩
  · rintro ⟨t,ht⟩
    exact lt_irrefl _ (by simpa [ht] using he t : w.re < w.re)
  · intro t
    have ht : ‖γ t‖ ≤ ‖x‖ := hx ⟨t,rfl⟩
    have hw := Complex.re_le_norm w
    change w.re ≤ ‖w‖ at hw
    rw [show w.re = ‖x‖ + 2 * ‖p‖ + 2 * ‖q‖ + 1 from Complex.ofReal_re _] at hw
    rw [dist_eq_norm, dist_eq_norm]
    linarith [norm_sub_le (γ t) p, norm_sub_norm_le w p, norm_nonneg q]
  · intro t
    have ht : ‖γ t‖ ≤ ‖x‖ := hx ⟨t,rfl⟩
    have hw := Complex.re_le_norm w
    change w.re ≤ ‖w‖ at hw
    rw [show w.re = ‖x‖ + 2 * ‖p‖ + 2 * ‖q‖ + 1 from Complex.ofReal_re _] at hw
    rw [dist_eq_norm, dist_eq_norm]
    linarith [norm_sub_le (γ t) q, norm_sub_norm_le w q, norm_nonneg p]

private theorem sphere_preconnected (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.sphere p r) := by
  let f : ℝ → ℂ := fun t => p + (r : ℂ) * γc t
  have cf : Continuous f := continuous_const.add
    (continuous_const.mul unitCircleCalibrated.cont)
  have hh : Metric.sphere p r = range f := by
    ext x
    rw [Metric.mem_sphere, dist_eq_norm]
    constructor
    · intro hx
      obtain ⟨t,ht⟩ := mem_range_γc_iff.mpr
        (show ‖(x-p)/(r : ℂ)‖ = 1 by
          rw [norm_div, hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne'])
      refine ⟨t, ?_⟩
      dsimp [f]
      rw [ht, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'), add_sub_cancel]
    · rintro ⟨t,rfl⟩
      dsimp [f]
      rw [add_sub_cancel_left, norm_mul, norm_γc, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [hh]
  exact (isConnected_range cf).isPreconnected

include hcont hper hinj hdich in
theorem outer_sphere {w p : ℂ} (hw : windingRho γ w < 0)
    (hfar : ∀ t, dist (γ t) p < dist w p) :
    Metric.sphere p (dist w p) ⊆ {z | windingRho γ z < 0} := by
  intro x hx
  change windingRho γ x < 0
  by_contra! h
  have hs := sphere_preconnected p (lt_of_le_of_lt dist_nonneg (hfar 0))
  obtain ⟨y,hy,he⟩ := hs.intermediate_value (show w ∈ Metric.sphere p (dist w p) from rfl)
    hx (continuous_windingRho hcont hper hinj hdich).continuousOn ⟨hw.le,h⟩
  obtain ⟨t,rfl⟩ := (windingRho_eq_zero_iff hcont hper hinj hdich y).mp he
  exact (hfar t).ne hy

include hcont hper hinj hdich in
private theorem exterior_connected (E : Set ℂ) (hE : E = {z | windingRho γ z < 0})
    (ho : IsOpen E) (hf : frontier E ⊆ range γ) : IsPreconnected E := by
  intro u v hu hv hc hu' hv'
  by_contra hn
  obtain ⟨p,hp,hpu⟩ := hu'
  obtain ⟨q,hq,hqv⟩ := hv'
  obtain ⟨w,hw,hw',hp',hq'⟩ := far_point hcont hper hinj p q
  have hwE := windingRho_neg_of_winding_eq_zero hcont hper hinj hdich hw' hw
  have force : ∀ (a b : Set ℂ) (y : ℂ), IsOpen a → IsOpen b →
      E ⊆ a ∪ b → ¬ (E ∩ (a ∩ b)).Nonempty → y ∈ E → y ∈ a →
      (∀ t, dist (γ t) y < dist w y) → w ∉ b := by
    intro a b y ha hb hcov hdis hy hya hfar hwb
    have hneg : windingRho γ y < 0 := by rw [hE] at hy; exact hy
    have hne : y ∉ range γ := fun h =>
      hneg.ne ((windingRho_eq_zero_iff hcont hper hinj hdich _).mpr h)
    obtain ⟨g,cg,hg⟩ := bearingLift_of_winding_zero hcont hper hinj hne
      (winding_eq_zero_of_windingRho_neg hcont hper hinj hdich hneg)
    have sub : Metric.sphere y (dist w y) ⊆ E := by
      rw [hE]; exact outer_sphere hcont hper hinj hdich hwE hfar
    refine no_fill (ho.inter ha) (show y ∈ E ∩ a from ⟨hy,hya⟩)
      (lt_of_le_of_lt dist_nonneg (hfar 0)) ?_
      (fun x => Circle.exp (2 * π * g x))
      (Circle.exp.continuous.comp (continuous_const.mul cg)) ?_
    · intro x hx hx'
      have hs := sphere_preconnected y (lt_of_le_of_lt dist_nonneg (hfar 0))
      obtain ⟨z,hz,hab⟩ := hs a b ha hb (sub.trans hcov)
        ⟨x,Metric.mem_sphere.mpr (by rw [dist_eq_norm]; exact hx),hx'.2⟩ ⟨w,rfl,hwb⟩
      exact hdis ⟨z,sub hz,hab⟩
    · intro x hx
      obtain ⟨t,rfl⟩ := split_frontier ho hf ha hb hcov hdis hx
      exact hg t
  have hn' : ¬ (E ∩ (v ∩ u)).Nonempty := by rwa [inter_comm v u]
  have hwe : w ∈ E := by rw [hE]; exact hwE
  exact Or.elim (hc hwe) (force v u q hv hu (by rwa [union_comm]) hn' hq hqv hq')
    (force u v p hu hv hc hn hp hpu hp')

include hcont hper hinj hdich in
private theorem interior_connected (D : Set ℂ) (hD : D = {z | 0 < windingRho γ z})
    (ho : IsOpen D) (hf : frontier D ⊆ range γ) : IsPreconnected D := by
  classical
  intro u v hu hv hc hu' hv'
  by_contra hn
  obtain ⟨p,hp,hpu⟩ := hu'
  obtain ⟨q,hq,hqv⟩ := hv'
  have src : ∀ x ∈ D, x ∉ range γ ∧ winding γ x = 1 := by
    intro x hx
    have h : 0 < windingRho γ x := by rw [hD] at hx; exact hx
    exact ⟨fun h' => h.ne' ((windingRho_eq_zero_iff hcont hper hinj hdich x).mpr h'),
      winding_eq_one_of_windingRho_pos hcont hper hinj hdich h⟩
  obtain ⟨a,ca,ha⟩ := alphaOnComplement_of_winding_one hcont hper hinj (src p hp).1 (src p hp).2
  obtain ⟨b,cb,hb⟩ := alphaOnComplement_of_winding_one hcont hper hinj (src q hq).1 (src q hq).2
  let U := D ∩ u
  have op : IsOpen U := ho.inter hu
  have fr : frontier U ⊆ range γ := split_frontier ho hf hu hv hc hn
  apply not_exists_alpha_univ hcont hper hinj
  refine ⟨U.piecewise b a, continuous_piecewise ?_ (cb.mono ?_) (ca.mono ?_), ?_⟩
  · intro x hx
    obtain ⟨t,rfl⟩ := fr hx
    rw [ha,hb]
  · rintro x hx (he : x = q)
    subst x
    rw [closure_eq_self_union_frontier] at hx
    exact Or.elim hx (fun h => hn ⟨q,hq,h.2,hqv⟩) (fun h => (src q hq).1 (fr h))
  · rw [op.isClosed_compl.closure_eq]
    rintro x hx (he : x = p)
    subst x
    exact hx ⟨hp,hpu⟩
  · intro t
    simp only [Set.piecewise, ha, hb, ite_self]

include hcont hper hinj hdich in
theorem sides {O : ℂ} (hO : O ∉ range γ) (hwO : winding γ O = 1) :
    IsConnected {z | 0 < windingRho γ z} ∧ IsConnected {z | windingRho γ z < 0} ∧
    range γ ⊆ closure {z | 0 < windingRho γ z} ∧
    range γ ⊆ closure {z | windingRho γ z < 0} := by
  classical
  let D := {z | 0 < windingRho γ z}
  let E := {z | windingRho γ z < 0}
  have c := continuous_windingRho hcont hper hinj hdich
  have od : IsOpen D := isOpen_lt continuous_const c
  have oe : IsOpen E := isOpen_lt c continuous_const
  have hOD : O ∈ D := windingRho_pos_of_winding_eq_one hcont hper hinj hdich hO hwO
  have ne : Disjoint D (closure E) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have hs : closure E ⊆ {z | windingRho γ z ≤ 0} :=
      closure_minimal (fun z h => (show windingRho γ z < 0 from h).le) (isClosed_le c continuous_const)
    exact (not_lt_of_ge (show windingRho γ x ≤ 0 from hs hx')) hx
  have fd : frontier D ⊆ range γ := by
    rw [od.frontier_eq]
    rintro x ⟨hx,h⟩
    have hs : closure D ⊆ {z | 0 ≤ windingRho γ z} :=
      closure_minimal (fun z a => (show 0 < windingRho γ z from a).le) (isClosed_le continuous_const c)
    exact (windingRho_eq_zero_iff hcont hper hinj hdich x).mp
      (le_antisymm (not_lt.mp h) (hs hx))
  have fe : frontier E ⊆ range γ := by
    rw [oe.frontier_eq]
    rintro x ⟨hx,h⟩
    exact (windingRho_eq_zero_iff hcont hper hinj hdich x).mp
      (le_antisymm (not_lt.mp (fun a => disjoint_left.mp ne a hx)) (not_lt.mp h))
  obtain ⟨w,hw,hw',hfar,_⟩ := far_point hcont hper hinj O O
  have hwe := windingRho_neg_of_winding_eq_zero hcont hper hinj hdich hw' hw
  have sub : Metric.sphere O (dist w O) ⊆ E :=
    outer_sphere hcont hper hinj hdich hwe hfar
  have full : ∀ U : Set ℂ, IsOpen U → O ∈ U → Disjoint U E →
      frontier U ⊆ range γ → range γ ⊆ frontier U := by
    intro U hu ho hd hsub
    rintro _ ⟨t,rfl⟩
    apply Classical.byContradiction
    intro h
    obtain ⟨f,cf,ef⟩ := proper_extension hcont hper hinj isClosed_frontier hsub h
    obtain ⟨g,cg,eg⟩ := bearingCorrection hcont hper hinj hO hwO
    refine no_fill hu ho (lt_of_le_of_lt dist_nonneg (hfar 0)) ?_
      (fun x => f x / Circle.exp (2 * π * g x))
      (cf.div' (Circle.exp.continuous.comp (continuous_const.mul cg))) ?_
    · intro x hx hxu
      exact disjoint_left.mp hd hxu (sub (Metric.mem_sphere.mpr (by rw [dist_eq_norm]; exact hx)))
    · intro x hx
      change f x / Circle.exp (2 * π * g x) = _
      rw [ef x hx]
      obtain ⟨s,rfl⟩ := hsub hx
      rw [paramPhase_apply hcont hper hinj, ← eg s, mul_div_cancel_right]
  refine ⟨⟨⟨O,hOD⟩, interior_connected hcont hper hinj hdich D rfl od fd⟩,
    ⟨⟨w,hwe⟩, exterior_connected hcont hper hinj hdich E rfl oe fe⟩,
    (full D od hOD (ne.mono_right subset_closure) fd).trans frontier_subset_closure, ?_⟩
  have fs : frontier (closure E)ᶜ ⊆ frontier E := by
    rw [frontier_compl, frontier_eq_closure_inter_closure, closure_closure,
      frontier_eq_closure_inter_closure]
    exact inter_subset_inter_right _ (closure_mono (compl_subset_compl.mpr subset_closure))
  have f := full (closure E)ᶜ isClosed_closure.isOpen_compl
    (disjoint_left.mp ne hOD) (disjoint_left.mpr (fun _ h e => h (subset_closure e)))
    (fs.trans fe)
  exact (f.trans fs).trans frontier_subset_closure

end SquarePeg.WindingSeparation
end
