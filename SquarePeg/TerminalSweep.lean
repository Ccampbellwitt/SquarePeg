import SquarePeg.SupportLabel

/-!
# An obstruction to sweeping a nonzero winding label to a support

Give an arm a real parameter increasing away from its supporting endpoint.
The observer at `y` sees a later subarc closed by its chord. We allow either
orientation and impose no continuity on the choice of the two endpoints.

If every observer in `[a,b]` sees nonzero winding, every linear height on
that interval has a strictly lower value *after* `b`. Consequently a connected
family carrying the observers cannot span arbitrarily small positive arm
parameters up to a fixed compact outer fiber.

The winding and crossing premises are explicit. No degree input or existence
of such a family for an arbitrary Jordan curve is asserted here.
-/

noncomputable section
namespace SquarePeg.TerminalSweep
open Set Mirror
open scoped unitInterval

variable {γ : ℝ → ℂ}

/-- The actual subarc, followed by the straight chord back to its start.
The order of `u` and `v` is free. -/
def arcChord (hc : Continuous γ) (u v : ℝ) : Path (γ u) (γ u) :=
  ((Path.segment u v).map hc).trans (Path.segment (γ v) (γ u))

/-- A genuine nonzero winding label on some subarc of the tail `[y,R]`.
For the outgoing arm use the arc from Z to P. On the incoming arm, reverse
the parameter from the shared endpoint and use the arc from P to X. -/
def TailLabel (hc : Continuous γ) (R y : ℝ) : Prop :=
  ∃ u ∈ Icc y R, ∃ v ∈ Icc y R,
    (∀ s : I, arcChord hc u v s ≠ γ y) ∧
    change (fun s => arcChord hc u v s - γ y) ≠ 0

/-- A direction is encoded by the imaginary coordinate after complex
multiplication. Translation is immaterial for comparisons. -/
def height (e z : ℂ) : ℝ := (e * z).im

theorem height_continuous (e : ℂ) : Continuous (height e) :=
  Complex.continuous_im.comp (continuous_const.mul continuous_id)

private theorem height_halfspace (e : ℂ) (r : ℝ) :
    Convex ℝ {z | r ≤ height e z} := by
  apply convex_halfSpace_ge
  constructor
  · intro x y
    simp [height, mul_add]
  · intro c x
    simp [height, mul_smul_comm]
    ring

theorem arcChord_halfplane (hc : Continuous γ) {e : ℂ} {a b u v r : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hh : ∀ t ∈ Icc a b, r ≤ height e (γ t)) (s : I) :
    r ≤ height e (arcChord hc u v s) := by
  have h : arcChord hc u v s ∈ range (arcChord hc u v) := mem_range_self s
  rw [arcChord, Path.trans_range, Path.range_segment] at h
  rcases h with ⟨t, ht⟩ | ht
  · rw [arcChord, ← ht]
    apply hh
    apply (convex_Icc a b : Convex ℝ (Icc a b)).segment_subset hu hv
    rw [← Path.range_segment]
    exact mem_range_self t
  · exact (height_halfspace e r).segment_subset (hh v hv) (hh u hu) ht

/-- A one-sided support at the observer annihilates every admissible label. -/
theorem no_label_at_minimum (hc : Continuous γ) {e : ℂ} (he : e ≠ 0) {y R : ℝ}
    (hmin : ∀ t ∈ Icc y R, height e (γ y) ≤ height e (γ t)) :
    ¬ TailLabel hc R y := by
  rintro ⟨u, hu, v, hv, ha, hn⟩
  apply hn
  apply SupportLabel.support_label_eq_zero he (arcChord hc u v).continuous
    (by rw [Path.target, Path.source]) ha
  intro s
  rw [mul_sub, Complex.sub_im, sub_nonneg]
  exact arcChord_halfplane hc hu hv hmin s

/-- Every direction has a strict drop beyond the *whole* observer interval.
Different observers may use different subarcs. -/
theorem swept_tail_strict_drop (hc : Continuous γ) {e : ℂ} (he : e ≠ 0)
    {a b R : ℝ} (hab : a ≤ b) (hb : b ≤ R)
    (h : ∀ y ∈ Icc a b, TailLabel hc R y) :
    ∃ t ∈ Ioc b R, ∀ y ∈ Icc a b, height e (γ t) < height e (γ y) := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (hab.trans hb)) ((height_continuous e).comp hc).continuousOn
  have hlt (y : ℝ) (hy : y ∈ Icc a b) : height e (γ t) < height e (γ y) := by
    by_contra! hle
    apply no_label_at_minimum hc he _ (h y hy)
    intro u hu
    exact hle.trans (hm ⟨hy.1.trans hu.1, hu.2⟩)
  refine ⟨t, ⟨?_, ht.2⟩, hlt⟩
  exact lt_of_not_ge fun htb => (lt_irrefl _) (hlt t ⟨ht.1, htb⟩)

variable {X : Type*} [TopologicalSpace X]

/-- The low and high observer can be on different roots. Connectivity, not
a parametrization of the roots, provides all the intermediate observers. -/
theorem connected_tail_drop (hc : Continuous γ) {e : ℂ} (he : e ≠ 0)
    {K : Set X} (hk : IsPreconnected K) {Y : X → ℝ} (hy : ContinuousOn Y K)
    {R : ℝ} (hl : ∀ x ∈ K, TailLabel hc R (Y x))
    {x₀ x₁ : X} (h₀ : x₀ ∈ K) (h₁ : x₁ ∈ K)
    (ho : Y x₀ ≤ Y x₁) (hR : Y x₁ ≤ R) :
    ∃ t ∈ Ioc (Y x₁) R, ∀ y ∈ Icc (Y x₀) (Y x₁),
      height e (γ t) < height e (γ y) := by
  apply swept_tail_strict_drop hc he ho hR
  intro y h
  obtain ⟨x, hx, rfl⟩ := hk.intermediate_value h₀ h₁ hy h
  exact hl x hx

/-- At a strictly supported arm endpoint, there is a uniform positive
parameter below which no observer connected to a fixed outer range can
lie. The bound depends only on the arc, the direction and the range. -/
theorem supported_sweep_floor (hc : Continuous γ) {e : ℂ} (he : e ≠ 0)
    {m R : ℝ} (hm : 0 < m) (hmR : m ≤ R)
    (hs : ∀ t ∈ Ioc 0 R, height e (γ 0) < height e (γ t)) :
    ∃ δ > 0, ∀ (K : Set X) (Y : X → ℝ), IsPreconnected K → ContinuousOn Y K →
      (∀ x ∈ K, TailLabel hc R (Y x)) →
      (∃ x ∈ K, Y x ∈ Icc m R) →
      ∀ x ∈ K, 0 < Y x → δ ≤ Y x := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hmR) ((height_continuous e).comp hc).continuousOn
  have hlt := hs t ⟨hm.trans_le ht.1, ht.2⟩
  obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp
    (((height_continuous e).comp hc).continuousAt (x := 0))
    (height e (γ t) - height e (γ 0)) (sub_pos.mpr hlt)
  refine ⟨min d m, lt_min hd hm, ?_⟩
  rintro K Y hk hy hl ⟨x₁, h₁, h₁m, h₁R⟩ x₀ h₀ hpos
  by_contra! hx
  obtain ⟨hxd, hxm⟩ := lt_min_iff.mp hx
  obtain ⟨u, hu, hu'⟩ := connected_tail_drop hc he hk hy hl h₀ h₁
    (hxm.le.trans h₁m) h₁R
  have htu : height e (γ t) ≤ height e (γ u) :=
    hmin ⟨h₁m.trans hu.1.le, hu.2⟩
  have hul := hu' (Y x₀) ⟨le_rfl, hxm.le.trans h₁m⟩
  have hclose := hnear (x := Y x₀) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hxd)
  rw [Real.dist_eq, abs_lt, Function.comp_apply, Function.comp_apply] at hclose
  linarith [hclose.2]

/-- No compact outer fiber with genuine labels can be joined to every
small positive cut on the same arm. The connected subset is allowed to
change with the cut. In particular no coherent choice of roots is needed. -/
theorem no_supported_terminal_sweep (hc : Continuous γ) {e : ℂ} (he : e ≠ 0)
    {R : ℝ} (hR : 0 < R)
    (hs : ∀ t ∈ Ioc 0 R, height e (γ 0) < height e (γ t))
    {G : Set X} {P Y : X → ℝ} (hy : ContinuousOn Y G)
    (ho : ∀ x ∈ G, 0 < Y x ∧ Y x < P x ∧ P x ≤ R)
    (hl : ∀ x ∈ G, TailLabel hc R (Y x))
    (hcomp : IsCompact {x ∈ G | P x = R})
    (hcross : ∀ ε ∈ Ioo 0 R, ∃ K ⊆ G, IsPreconnected K ∧
      (∃ x ∈ K, P x = ε) ∧ (∃ x ∈ K, P x = R)) : False := by
  obtain ⟨K, hK, _, _, x, hx, hxR⟩ :=
    hcross (R/2) ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, hmin⟩ := hcomp.exists_isMinOn
    ⟨x, hK hx, hxR⟩ (hy.mono (fun _ h => h.1))
  obtain ⟨ha₀, hap, hpR⟩ := ho a ha.1
  obtain ⟨δ, hδ, hf⟩ := supported_sweep_floor (X := X) hc he ha₀
    (hap.le.trans hpR) hs
  obtain ⟨L, hL, hconn, ⟨u, hu, huε⟩, v, hv, hvR⟩ :=
    hcross (min δ (R/2)) ⟨lt_min hδ (by linarith), min_lt_of_right_lt (by linarith)⟩
  have ov := ho v (hL hv)
  have ou := ho u (hL hu)
  have floor := hf L Y hconn (hy.mono hL) (fun b hb => hl b (hL hb))
    ⟨v, hv, hmin ⟨hL hv, hvR⟩, ov.2.1.le.trans ov.2.2⟩ u hu ou.1
  exact (not_lt.mpr floor) (ou.2.1.trans_le (huε.le.trans (min_le_left _ _)))

end SquarePeg.TerminalSweep
