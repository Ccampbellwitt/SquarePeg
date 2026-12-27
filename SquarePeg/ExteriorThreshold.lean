import SquarePeg.PredictionCrossing
import SquarePeg.PocketContactOrder

/-!
# An exterior interval where the chord phase switches branches

The affine line of the wall predictions misses the entire line through
the two marks. Consequently a calibrated chord phase can never equal a
half turn on the closed nonnegative part of the prediction segment.
The wall turn still places the two endpoints on opposite sides of a
threshold. Successive points of the closed part across that threshold
bound a strictly negative excursion. No finiteness or transversality
of boundary contacts is needed.
-/

noncomputable section
namespace SquarePeg.ExteriorThreshold
open Set Real SidePasting Transport Mirror Encounter
  PredictionCrossing PocketContactOrder

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ} {T : Set Triple}

/-- The imaginary part is affine in the observation point. -/
private theorem im_affine (U V X Y : ℂ) (t : ℝ) :
    (cross U V (X + (t : ℂ) * (Y - X))).im =
      (1 - t) * (cross U V X).im + t * (cross U V Y).im := by
  simp [cross, Complex.mul_im, Complex.mul_re]
  ring

/-- The wall prediction line and the mark line have different constant
values of the same affine determinant. -/
theorem avoid (A : Reading) (τ : ℝ) :
    segPoint A τ ≠ A.R ∧ segPoint A τ ≠ Complex.I ∧
      ¬ Inside A.R Complex.I (segPoint A τ) := by
  have hunit : ‖A.R‖ ^ 2 = 1 := by rw [A.unit]; norm_num
  have hne : A.R.re + A.R.im ≠ 1 := by
    intro he
    rcases unit_end hunit he with h | h
    · exact A.ne h
    · have hrc := A.inj A.r A.c A.data.rc A.data.short
      rw [A.data.atR, A.data.atC] at hrc
      exact hrc h
  have hzero : (cross P (P * A.R) (segPoint A τ)).im = 0 := by
    rw [segPoint, im_affine]
    simp [cross]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, im_R, hunit] at hzero
    exact hne (sub_eq_zero.mp hzero).symm
  · intro h
    rw [h, im_C] at hzero
    exact hne (sub_eq_zero.mp hzero).symm
  · rintro ⟨t, _, h⟩
    rw [h, im_affine, im_R, im_C, hunit] at hzero
    exact hne (by linear_combination -hzero)

/-- The corrected phase also reads the chord on the boundary as long
as both anchors are avoided. -/
theorem spin_nonnegative {γ : ℝ → ℂ} {a : Sectors γ}
    (cal : SidePasting.Calibrated a) {x y : ℝ} {Z : ℂ}
    (hz : 0 ≤ a.ρ Z) (hx : Z ≠ γ x) (hy : Z ≠ γ y) :
    Spin (cross (γ x) (γ y) Z) (chordPhase a x y Z) := by
  have hs (t : ℝ) (ht : Z ≠ γ t) :
      Spin (Z - γ t) (a.ψ (γ t) Z + t) := by
    apply Spin.of_bearing
    rw [mul_add, Circle.exp_add, a.lift _ (mem_range_self t) Z hz ht.symm,
      cal.param, div_mul_cancel]
  rw [chordPhase, sub_eq_add_neg]
  exact (hs x hx).mul (hs y hy).star

theorem inside_of_half_nonnegative {γ : ℝ → ℂ} {a : Sectors γ}
    (cal : SidePasting.Calibrated a) {x y : ℝ} {Z : ℂ}
    (hz : 0 ≤ a.ρ Z) (hx : Z ≠ γ x) (hy : Z ≠ γ y)
    {n : ℤ} (he : chordPhase a x y Z = 1 / 2 + n) :
    Inside (γ x) (γ y) Z := by
  apply inside_of_half hx hy (n := n)
  rw [← he]
  exact spin_nonnegative cal hz hx hy

theorem phase_ne_half (u : UnitPair A k b s d T) {τ : ℝ}
    (hz : 0 ≤ k.ρ (segPoint A τ)) (n : ℤ) :
    chordPhase k A.r A.c (segPoint A τ) ≠ 1 / 2 + n := by
  intro he
  obtain ⟨hR, hi, hseg⟩ := avoid A τ
  have hr : segPoint A τ ≠ A.γ A.r := by rw [A.data.atR]; exact hR
  have hc : segPoint A τ ≠ A.γ A.c := by rw [A.data.atC]; exact hi
  apply hseg
  simpa only [A.data.atR, A.data.atC] using
    inside_of_half_nonnegative u.calibrated hz hr hc he

theorem continuousOn_phase (A : Reading) (k : Sectors A.γ) :
    ContinuousOn (fun τ => chordPhase k A.r A.c (segPoint A τ))
      {τ | 0 ≤ k.ρ (segPoint A τ)} := by
  have hc (t : ℝ) (ht : ∀ τ, segPoint A τ ≠ A.γ t) :
      ContinuousOn (fun τ => k.ψ (A.γ t) (segPoint A τ) + t)
        {τ | 0 ≤ k.ρ (segPoint A τ)} := by
    have hp : Continuous (fun τ => (A.γ t, segPoint A τ)) :=
      continuous_const.prodMk continuous_segPoint
    have hψ : ContinuousOn (fun τ => k.ψ (A.γ t) (segPoint A τ))
        {τ | 0 ≤ k.ρ (segPoint A τ)} :=
      k.cont.comp hp.continuousOn
        (fun τ hτ => ⟨mem_range_self t, hτ, (ht τ).symm⟩)
    exact hψ.add continuousOn_const
  have hr (τ : ℝ) : segPoint A τ ≠ A.γ A.r := by
    rw [A.data.atR]
    exact (avoid A τ).1
  have hi (τ : ℝ) : segPoint A τ ≠ A.γ A.c := by
    rw [A.data.atC]
    exact (avoid A τ).2.1
  exact (hc A.r hr).sub (hc A.c hi)

/-- Last low point, then first high point of the restricted phase.
Continuity on the closed nonnegative set is enough. -/
private theorem ordered_gap {g f : ℝ → ℝ} {h : ℝ}
    (hg : Continuous g) (hf : ContinuousOn f {t | 0 ≤ g t})
    (g0 : 0 < g 0) (g1 : 0 < g 1) (hne : ∀ t, 0 ≤ g t → f t ≠ h)
    (h0 : f 0 ≤ h) (h1 : h ≤ f 1) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ g x = 0 ∧ g y = 0 ∧
      (∀ t ∈ Ioo x y, g t < 0) ∧ f x < h ∧ h < f y := by
  have hs : IsClosed {t | 0 ≤ g t} := isClosed_le continuous_const hg
  have hl : IsClosed {t | 0 ≤ g t ∧ f t ≤ h} :=
    hs.isClosed_le hf continuousOn_const
  have hr : IsClosed {t | 0 ≤ g t ∧ h ≤ f t} :=
    hs.isClosed_le continuousOn_const hf
  obtain ⟨x, ⟨hx, hxg, hxf⟩, last⟩ :=
    (isCompact_Icc.inter_right hl).exists_isGreatest
      (s := Icc 0 1 ∩ {t | 0 ≤ g t ∧ f t ≤ h})
      ⟨0, ⟨le_rfl, zero_le_one⟩, g0.le, h0⟩
  obtain ⟨y, ⟨hy, hyg, hyf⟩, first⟩ :=
    (isCompact_Icc.inter_right hr).exists_isLeast
      (s := Icc x 1 ∩ {t | 0 ≤ g t ∧ h ≤ f t})
      ⟨1, ⟨hx.2, le_rfl⟩, g1.le, h1⟩
  have hxl := lt_of_le_of_ne hxf (hne x hxg)
  have hyr := lt_of_le_of_ne hyf (hne y hyg).symm
  have hxy : x < y := hy.1.lt_of_ne (fun he =>
    (hxl.trans hyr).ne (congrArg f he))
  have hneg : ∀ t ∈ Ioo x y, g t < 0 := by
    intro t ht
    by_contra! ht0
    rcases le_total (f t) h with hlo | hhi
    · exact (not_le.mpr ht.1) (last (show t ∈ Icc 0 1 ∩ {z | 0 ≤ g z ∧ f z ≤ h} from
        ⟨⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩, ht0, hlo⟩))
    · exact (not_le.mpr ht.2) (first (show t ∈ Icc x 1 ∩ {z | 0 ≤ g z ∧ h ≤ f z} from
        ⟨⟨ht.1.le, ht.2.le.trans hy.2⟩, ht0, hhi⟩))
  have hcl := closure_minimal
    (show Ioo x y ⊆ {t | g t ≤ 0} from fun t ht => (hneg t ht).le)
    (isClosed_le hg continuous_const)
  rw [closure_Ioo hxy.ne] at hcl
  have ex : g x = 0 := le_antisymm (hcl (left_mem_Icc.mpr hxy.le)) hxg
  have ey : g y = 0 := le_antisymm (hcl (right_mem_Icc.mpr hxy.le)) hyg
  exact ⟨x, y, hx.1.lt_of_ne (by intro he; rw [← he] at ex; exact g0.ne' ex),
    hxy, hy.2.lt_of_ne (by intro he; rw [he] at ey; exact g1.ne' ey),
    ex, ey, hneg, hxl, hyr⟩

private theorem half_between {u v : ℝ}
    (h : ⌊u + 1 / 2⌋ < ⌊v + 1 / 2⌋) :
    ∃ n : ℤ, u ≤ 1 / 2 + n ∧ 1 / 2 + (n : ℝ) ≤ v := by
  refine ⟨⌊u + 1 / 2⌋, ?_, ?_⟩
  · linarith [Int.lt_floor_add_one (u + 1 / 2)]
  · have hle : (⌊u + 1 / 2⌋ : ℝ) + 1 ≤ ⌊v + 1 / 2⌋ := by
      exact_mod_cast Int.add_one_le_of_lt h
    linarith [Int.floor_le (v + 1 / 2)]

/-- A strict exterior excursion on the wall prediction segment, with
contact phases lying on opposite sides of a common half-integer. -/
theorem exists_excursion (u : UnitPair A k b s d T) :
    ∃ x y : ℝ, ∃ n : ℤ, 0 < x ∧ x < y ∧ y < 1 ∧
      k.ρ (segPoint A x) = 0 ∧ k.ρ (segPoint A y) = 0 ∧
      (∀ t ∈ Ioo x y, k.ρ (segPoint A t) < 0) ∧
      ((chordPhase k A.r A.c (segPoint A x) < 1 / 2 + n ∧
        1 / 2 + (n : ℝ) < chordPhase k A.r A.c (segPoint A y)) ∨
       (chordPhase k A.r A.c (segPoint A y) < 1 / 2 + n ∧
        1 / 2 + (n : ℝ) < chordPhase k A.r A.c (segPoint A x))) := by
  let f := fun τ => chordPhase k A.r A.c (segPoint A τ)
  let g := fun τ => k.ρ (segPoint A τ)
  have hg : Continuous g := k.cr.comp continuous_segPoint
  have hf : ContinuousOn f {t | 0 ≤ g t} := continuousOn_phase A k
  have g0 : 0 < g 0 := by simpa only [g, segPoint_zero] using u.interior.1
  have g1 : 0 < g 1 := by simpa only [g, segPoint_one] using u.interior.2
  have havoid (n : ℤ) (t : ℝ) (ht : 0 ≤ g t) : f t ≠ 1 / 2 + n :=
    phase_ne_half u (τ := t) ht n
  have hne : ⌊f 0 + 1 / 2⌋ ≠ ⌊f 1 + 1 / 2⌋ := by
    obtain ⟨m, hm, _, he⟩ := marks_turn u
    have hd : branch k A.r A.c P ≠ branch k A.r A.c (P * A.R) := by
      intro h
      exact hm (he.symm.trans (sub_eq_zero.mpr h))
    simpa only [f, segPoint_zero, segPoint_one, branch] using hd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨n, h₀, h₁⟩ := half_between hlt
    obtain ⟨x, y, hx, hxy, hy, ex, ey, hneg, hl, hr⟩ :=
      ordered_gap hg hf g0 g1 (havoid n) h₀ h₁
    exact ⟨x, y, n, hx, hxy, hy, ex, ey, hneg, Or.inl ⟨hl, hr⟩⟩
  · obtain ⟨n, h₁, h₀⟩ := half_between hgt
    obtain ⟨x, y, hx, hxy, hy, ex, ey, hneg, hl, hr⟩ :=
      ordered_gap (f := fun t => -f t) (h := -(1 / 2 + (n : ℝ)))
        hg hf.neg g0 g1 (fun t ht he => havoid n t ht (neg_injective he))
        (neg_le_neg h₀) (neg_le_neg h₁)
    exact ⟨x, y, n, hx, hxy, hy, ex, ey, hneg,
      Or.inr ⟨neg_lt_neg_iff.mp hr, neg_lt_neg_iff.mp hl⟩⟩

end SquarePeg.ExteriorThreshold
end
