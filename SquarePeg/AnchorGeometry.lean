import SquarePeg.SignIdentification

/-! Two horizontal first hits for exterior arguments and two supporting
lines for interior arguments. Only positivity at one point is needed. -/

noncomputable section
namespace SquarePeg.AnchorGeometry
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart
  RhoAlphaConstruction SignIdentification Topology
open scoped unitInterval

variable {γ : ℝ → ℂ} (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
  {O : ℂ}

include hcont hper in
theorem winding_eq_zero_of_re_lt {Z : ℂ}
    (hZ : ∀ t : ℝ, Z.re < (γ t).re) : winding γ Z = 0 := by
  have hreads : Reads (fun s : I => γ (s : ℝ) - Z)
      (fun s => Complex.arg (γ (s : ℝ) - Z)) := by
    constructor
    · rw [continuous_iff_continuousAt]
      intro s
      apply ContinuousAt.comp' _ _
      · apply Complex.continuousAt_arg
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
          rw [Complex.sub_re]
          exact sub_pos.mpr (hZ _)))
      · exact ((hcont.comp continuous_subtype_val).sub continuous_const).continuousAt
    · intro s
      rfl
  unfold winding
  rw [hreads.eval]
  have heq : γ ((1 : I) : ℝ) = γ ((0 : I) : ℝ) := by
    show γ (1 : ℝ) = γ 0
    simpa using hper 0
  rw [heq]
  simp

include hcont hper hinj in
private theorem wind_ne_zero {W : ℂ} (hW : 0 ≤ windingRho γ W)
    (hoff : W ∉ range γ) : winding γ W ≠ 0 := by
  intro hw
  have hpos := lt_of_le_of_ne hW (Ne.symm (mt
    (LiftRedundancy.windingRho_eq_zero_iff hcont hper hinj W).mp hoff))
  unfold windingRho at hpos
  rw [hw, if_neg zero_ne_one, neg_one_mul] at hpos
  exact (not_lt.mpr (neg_nonpos.mpr Metric.infDist_nonneg)) hpos

include hcont hper hinj in
private theorem supports :
    ∃ a b : ℝ, ∀ W : ℂ, 0 ≤ windingRho γ W →
      (γ a).re ≤ W.re ∧ W.re ≤ (γ b).re := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (isCompact_range hcont hper hinj).exists_isMinOn
    ⟨γ 0, 0, rfl⟩ Complex.continuous_re.continuousOn
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (isCompact_range hcont hper hinj).exists_isMaxOn
    ⟨γ 0, 0, rfl⟩ Complex.continuous_re.continuousOn
  refine ⟨a, b, fun W hW => ?_⟩
  by_cases hm : W ∈ range γ
  · exact ⟨ha hm, hb hm⟩
  have hn := wind_ne_zero hcont hper hinj hW hm
  constructor
  · by_contra! h
    exact hn (winding_eq_zero_of_re_lt hcont hper
      (fun t => lt_of_lt_of_le h (ha ⟨t, rfl⟩)))
  · by_contra! h
    exact hn (winding_eq_zero_of_re_gt hcont hper
      (fun t => lt_of_le_of_lt (hb ⟨t, rfl⟩) h))

include hcont hper hinj in
theorem first_hit (hO : 0 < windingRho γ O) (v : ℂ)
    (hend : windingRho γ (O + v) < 0) :
    ∃ a t : ℝ, 0 < t ∧ γ a = O + (t : ℂ) * v ∧
      ∀ s : ℝ, 0 ≤ s → s < t → 0 < windingRho γ (O + (s : ℂ) * v) := by
  let f : ℝ → ℝ := fun s => windingRho γ (O + (s : ℂ) * v)
  have hf : Continuous f := (LiftRedundancy.continuous_windingRho hcont hper hinj).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have h0 : 0 < f 0 := by simpa [f] using hO
  have h1 : f 1 < 0 := by simpa [f] using hend
  let S := Icc (0 : ℝ) 1 ∩ {s | f s ≤ 0}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨t, ht, hleast⟩ := hc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, h1.le⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (by
    intro he
    have hh : f t ≤ 0 := ht.2
    rw [← he] at hh
    exact (not_le.mpr h0) hh)
  have hpre : ∀ s : ℝ, 0 ≤ s → s < t → 0 < f s := by
    intro s hs hst
    exact lt_of_not_ge fun h => (not_le.mpr hst) (hleast
      ⟨⟨hs, le_trans hst.le ht.1.2⟩, h⟩)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht0.le hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f t) (f 0) from ⟨ht.2, h0.le⟩)
  have hst : s = t := hs.2.eq_or_lt.resolve_right fun h => (hpre s hs.1 h).ne' he
  subst s
  obtain ⟨a, ha⟩ := (LiftRedundancy.windingRho_eq_zero_iff hcont hper hinj
    (O + (t : ℂ) * v)).mp he
  exact ⟨a, t, ht0, ha, hpre⟩

private theorem slit_of_first_hit {v A : ℂ} {t : ℝ}
    (hO : 0 < windingRho γ O) (ht : 0 < t) (ha : A = O + (t : ℂ) * v)
    (hpre : ∀ s : ℝ, 0 ≤ s → s < t → 0 < windingRho γ (O + (s : ℂ) * v))
    (W : ℂ) (hw : windingRho γ W ≤ 0) (hne : W ≠ A) :
    (A - W) / (O - W) ∈ Complex.slitPlane := by
  have hden : O - W ≠ 0 := sub_ne_zero.mpr (fun h => (not_le.mpr hO) (h.symm ▸ hw))
  let z := (A - W) / (O - W)
  change z ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  have hz : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [h.2]
  have hn : z.re ≠ 0 := by
    intro he
    have hzero : z = 0 := by rw [← hz, he, Complex.ofReal_zero]
    exact div_ne_zero (sub_ne_zero.mpr hne.symm) hden hzero
  have hr : z.re < 0 := lt_of_le_of_ne h.1 hn
  have hd : 0 < 1 - z.re := by linarith
  have hs := hpre (t / (1 - z.re)) (div_pos ht hd).le
    ((div_lt_iff₀ hd).mpr (by nlinarith [mul_neg_of_pos_of_neg ht hr]))
  have he : (z.re : ℂ) * (O - W) = A - W := by
    rw [hz]
    exact div_mul_cancel₀ _ hden
  rw [ha] at he
  have hd' : (1 : ℂ) - (z.re : ℂ) ≠ 0 := by
    exact_mod_cast hd.ne'
  have heq : O + ((t / (1 - z.re) : ℝ) : ℂ) * v = W := by
    push_cast
    field_simp
    linear_combination -he
  rw [heq] at hs
  exact (not_le.mpr hs) hw

include hcont hper hinj in
private theorem horizontal_hits (hO : 0 < windingRho γ O) :
    ∃ a b : ℝ, (γ a).re < O.re ∧ O.re < (γ b).re ∧
      (∀ W : ℂ, windingRho γ W ≤ 0 → W ≠ γ a →
        (γ a - W) / (O - W) ∈ Complex.slitPlane) ∧
      (∀ W : ℂ, windingRho γ W ≤ 0 → W ≠ γ b →
        (γ b - W) / (O - W) ∈ Complex.slitPlane) := by
  obtain ⟨p, q, h⟩ := supports hcont hper hinj
  let x := (γ p).re - O.re - 1
  let y := (γ q).re - O.re + 1
  have hp := h O hO.le
  have hx : x < 0 := by unfold x; linarith [hp.1]
  have hy : 0 < y := by unfold y; linarith [hp.2]
  have hl : windingRho γ (O + (x : ℂ)) < 0 := by
    by_contra! he
    have hh := (h _ he).1
    simp only [Complex.add_re, Complex.ofReal_re, x] at hh
    linarith
  have hr : windingRho γ (O + (y : ℂ)) < 0 := by
    by_contra! he
    have hh := (h _ he).2
    simp only [Complex.add_re, Complex.ofReal_re, y] at hh
    linarith
  obtain ⟨a, s, hs, ha, hpa⟩ := first_hit hcont hper hinj hO x hl
  obtain ⟨b, t, ht, hb, hpb⟩ := first_hit hcont hper hinj hO y hr
  refine ⟨a, b, ?_, ?_, slit_of_first_hit hO hs ha hpa, slit_of_first_hit hO ht hb hpb⟩
  · simp only [ha, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_neg_of_pos_of_neg hs hx]
  · simp only [hb, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_pos ht hy]

include hcont hper hinj in
theorem exists_exterior_anchors (hO : 0 < windingRho γ O) :
    ∃ a b : ℝ, γ a ≠ γ b ∧
      (∀ W : ℂ, windingRho γ W ≤ 0 → W ≠ γ a →
        (γ a - W) / (O - W) ∈ Complex.slitPlane) ∧
      (∀ W : ℂ, windingRho γ W ≤ 0 → W ≠ γ b →
        (γ b - W) / (O - W) ∈ Complex.slitPlane) := by
  obtain ⟨a, b, ha, hb, h⟩ := horizontal_hits hcont hper hinj hO
  exact ⟨a, b, fun he => (ha.trans hb).ne (congrArg Complex.re he), h⟩

include hcont hper hinj in
theorem exists_interior_anchors (hO : 0 < windingRho γ O) :
    ∃ a b : ℝ, γ a ≠ γ b ∧ ∀ W : ℂ, 0 ≤ windingRho γ W →
      (γ a).re ≤ W.re ∧ W.re ≤ (γ b).re := by
  obtain ⟨p, q, hp, hq, -⟩ := horizontal_hits hcont hper hinj hO
  obtain ⟨a, b, h⟩ := supports hcont hper hinj
  have hl := (h (γ p) (LiftRedundancy.windingRho_apply_curve (γ := γ) p).ge).1
  have hr := (h (γ q) (LiftRedundancy.windingRho_apply_curve (γ := γ) q).ge).2
  refine ⟨a, b, fun he => ?_, h⟩
  rw [he] at hl
  linarith

end SquarePeg.AnchorGeometry
end
