import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! An earlier point of a terminal arc cannot uniformly contract toward the tip. -/
namespace SquarePeg.Exchange
open Set Filter Topology

/-- In every small initial interval there is a point minimizing the
radius on its entire remaining tail. No radial monotonicity is needed. -/
theorem tail_minimum {f : ℝ → ℝ} (hf : Continuous f) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hp : ∀ t ∈ Ioc 0 R, f 0 < f t) :
    ∃ t ∈ Ioo 0 r, ∀ s ∈ Icc t R, f t ≤ f s := by
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hrR)
    hf.continuousOn
  have hlt := hp a ⟨hr.trans_le ha.1, ha.2⟩
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), f t < f a :=
    (hf.continuousWithinAt : ContinuousWithinAt f (Ioi 0) 0).eventually
      (gt_mem_nhds hlt)
  obtain ⟨u, hu, hu'⟩ := (hnear.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr))).exists
  have huR := hu'.2.le.trans hrR
  obtain ⟨t, ht, htmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huR)
    hf.continuousOn
  have hta : f t < f a := lt_of_le_of_lt (htmin (left_mem_Icc.mpr huR)) hu
  exact ⟨t, ⟨hu'.1.trans_le ht.1, lt_of_not_ge fun h =>
    (not_le.mpr hta) (hmin ⟨h, ht.2⟩)⟩, fun _ hs => htmin ⟨ht.1.trans hs.1, hs.2⟩⟩

/-- A terminal G contact with linear order ABC cannot occur at all
small preceding distances t from the same terminal parameter p. -/
theorem terminal_germ (γ : ℝ → ℂ) (hc : Continuous γ) (p : ℝ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hi : InjOn γ (Icc (p-R) p)) :
    ∃ t ∈ Ioo 0 r, ∀ s ∈ Icc t R,
      γ (p-s) ≠ γ p + ((1-Complex.I)/2) * (γ (p-t) - γ p) := by
  let f := fun t => ‖γ (p-t) - γ p‖
  have hf : Continuous f :=
    ((hc.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
  have hp : ∀ t ∈ Ioc 0 R, f 0 < f t := by
    intro t ht
    simp only [f, sub_zero, sub_self, norm_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith, le_rfl⟩ (by linarith [ht.1])))
  obtain ⟨t, ht, hm⟩ := tail_minimum hf hr hrR hp
  refine ⟨t,ht,?_⟩
  intro s hs he
  have hn : ‖((1-Complex.I)/2 : ℂ)‖ < 1 := by
    have h := Complex.sq_norm ((1-Complex.I)/2)
    norm_num [Complex.normSq_apply] at h ⊢
    nlinarith
  have hpos := hp t ⟨ht.1, ht.2.le.trans hrR⟩
  have hzero : f 0 = 0 := by simp [f]
  have hsmall : ‖((1-Complex.I)/2 : ℂ)‖ * f t < f t :=
    mul_lt_of_lt_one_left (hzero ▸ hpos) hn
  apply (not_lt.mpr (hm s hs))
  change ‖γ (p-s) - γ p‖ < f t
  rw [he, add_sub_cancel_left, norm_mul]
  exact hsmall

end SquarePeg.Exchange
