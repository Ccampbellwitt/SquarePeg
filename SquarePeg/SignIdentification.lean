import SquarePeg.CommonWinding

/-!
# Sign identification: winding `1` versus chord degree `1`

Forty-eighth pass (December 25).  Collin chose "Sign
identification m = 1 from winding-1 point".  Pass 46 proved
the chord degree is constantly a sign `m ∈ {1, -1}` under
the curve hypotheses (continuity, period `1`, strip
injectivity), with the reversed circle realizing `m = -1`
and failing the winding dichotomy.  The remaining chord
content was the sign identification: does a point of
winding `1` force `m = 1`?

Pass criteria, stated in advance.  Close: winding `1`
somewhere implies chord degree `1`, by a support-point
first/last-crossing computation.  Kill: a countermodel
satisfying the curve hypotheses with a winding-`1` point
and chord degree `-1`, or the proof needs a named Jordan
lemma.  Conditional: the exact named lemma (local winding
values near the curve) shown sufficient, with its strength
identified.

Verdict: conditional.  The reduction to a local statement
is proved completely: winding is constant along any segment
avoiding the curve (`winding_eq_on_segment`), winding
vanishes east of the curve (`winding_eq_zero_of_re_gt`,
`exists_winding_eq_zero_east`), and a winding-`1` point
produces winding-`1` points arbitrarily close to the curve
(`exists_winding_one_near_range`, first crossing of the
segment to a far eastern point).  Hence the named local
hypothesis `LocalWindingSign` -- near every curve point,
winding off the curve is `0` or the chord degree --
implies the sign identification
(`chordDegreeOne_of_localWindingSign`).  The local
hypothesis also globalizes
(`winding_eq_zero_or_chordDeg_of_localWindingSign`: every
winding value is `0` or the chord degree), and at chord
degree `1` it is exactly the winding dichotomy
(`localWindingSign_iff_dichotomy_of_chordDeg_eq_one`).  The
hypothesis is not vacuous: `TwoLifts` implies it
(`localWindingSign_of_twoLifts`), via the dichotomy and
chord degree `1`.  What is not proved is
`LocalWindingSign` itself from the curve hypotheses: it is
the Jordan-arc separation content (winding near a curve
point takes only the values `0` and `m`), and the
support-point first/last-crossing computation of pass 46
does not supply it -- that computation pins the argument
change of the outer arc at an intermediate level, while
the middle arc's change, which is where a winding-`1`
point east of the level would register, is exactly the
uncontrolled term.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.SignIdentification
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart
  RhoAlphaConstruction LiftRedundancy ChordDegree Topology
open scoped unitInterval

variable {γ : ℝ → ℂ}

/-- A continuous integer-valued function on a closed interval
is constant there. -/
theorem eq_of_continuousOn_int_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hint : ∀ x ∈ Icc a b, ∃ n : ℤ, f x = n)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x = f y := by
  have aux : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      f x = f y := by
    intro x y hx hy hxy
    by_contra hne
    have contra : ∀ {z : ℝ}, z ∈ Icc x y → ∀ {c : ℝ},
        (∃ m : ℤ, c = m) → f z ≠ c + 1 / 2 := by
      intro z hz c hc hfz
      obtain ⟨m, hm⟩ := hc
      subst hm
      obtain ⟨k, hk⟩ := hint z ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩
      have h2 : ((2 * k : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have h3 : 2 * k = 2 * m + 1 := by exact_mod_cast h2
      omega
    have hsub : Icc x y ⊆ Icc a b := fun z hz =>
      ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨m, hm⟩ := hint x hx
      obtain ⟨n, hn⟩ := hint y hy
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hxy (hf.mono hsub)
        (show f x + 1 / 2 ∈ Icc (f x) (f y) from
          ⟨by linarith, by
            have h1 : m < n := by exact_mod_cast (by linarith : (m : ℝ) < n)
            have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h1
            linarith⟩)
      exact contra hz ⟨m, hm⟩ hfz
    · obtain ⟨m, hm⟩ := hint y hy
      obtain ⟨n, hn⟩ := hint x hx
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hxy (hf.mono hsub)
        (show f y + 1 / 2 ∈ Icc (f y) (f x) from
          ⟨by linarith, by
            have h1 : m < n := by exact_mod_cast (by linarith : (m : ℝ) < n)
            have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h1
            linarith⟩)
      exact contra hz ⟨m, hm⟩ hfz
  rcases le_total x y with h | h
  · exact aux hx hy h
  · exact (aux hy hx h).symm

section SegmentConstancy
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

include hcont hper hinj in
/-- Winding is constant along a segment avoiding the curve:
continuous and integer-valued there. -/
theorem winding_eq_on_segment {Z W : ℂ}
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • Z + t • W ∉ range γ) :
    winding γ Z = winding γ W := by
  set f : ℝ → ℝ := fun t => winding γ ((1 - t) • Z + t • W) with hf
  have hsegcont : Continuous fun t : ℝ => (1 - t) • Z + t • W := by
    fun_prop
  have hcontf : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.comp (continuousOn_winding_compl hcont hper hinj)
      hsegcont.continuousOn
    intro t ht
    exact havoid t ht
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, f t = n := by
    intro t ht
    exact winding_int hcont hper (havoid t ht)
  have h := eq_of_continuousOn_int_Icc hcontf hint
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  simpa [f] using h

private theorem bearing_coe_eq {z : ℂ} (hz : z ≠ 0) :
    (bearing z : ℂ) = z / ‖z‖ := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hb : (bearing z : ℂ) = Complex.exp (Complex.arg z * Complex.I) := by
    unfold bearing
    rw [Circle.coe_exp]
  rw [hb, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.mpr hz),
    mul_comm]
  exact h

private theorem exp_arg_neg_add_pi {z : ℂ} (hz : z ≠ 0) :
    Circle.exp (Complex.arg (-z) + π) = bearing z := by
  apply Circle.ext
  rw [Circle.coe_exp, bearing_coe_eq hz]
  have harg : Complex.exp (Complex.arg (-z) * Complex.I) = (-z) / ‖z‖ := by
    have h := bearing_coe_eq (neg_ne_zero.mpr hz)
    rw [norm_neg] at h
    have hb : (bearing (-z) : ℂ) =
        Complex.exp (Complex.arg (-z) * Complex.I) := by
      unfold bearing
      rw [Circle.coe_exp]
    rw [hb] at h
    exact h
  have hexp : Complex.exp ((Complex.arg (-z) + π : ℝ) * Complex.I) =
      -Complex.exp (Complex.arg (-z) * Complex.I) := by
    rw [show ((Complex.arg (-z) + π : ℝ) : ℂ) * Complex.I =
        Complex.arg (-z) * Complex.I + π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hexp, harg]
  field_simp

include hcont hper in
/-- Winding vanishes at any point strictly east of the whole
curve: the argument lift `arg (-(γ s - Z)) + π` is
continuous there and returns to its start. -/
theorem winding_eq_zero_of_re_gt {Z : ℂ}
    (hZ : ∀ t : ℝ, (γ t).re < Z.re) :
    winding γ Z = 0 := by
  have hne : ∀ s : I, γ (s : ℝ) - Z ≠ 0 := by
    intro s h
    have h1 := hZ (s : ℝ)
    have h2 : (γ (s : ℝ)).re = Z.re := by
      have h3 := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.zero_re] at h3
      linarith
    linarith
  have hreads : Reads (fun s : I => γ (s : ℝ) - Z)
      (fun s => Complex.arg (-(γ (s : ℝ) - Z)) + π) := by
    constructor
    · apply Continuous.add _ continuous_const
      rw [continuous_iff_continuousAt]
      intro s
      apply ContinuousAt.comp' _ _
      · apply Complex.continuousAt_arg
        apply Complex.mem_slitPlane_iff.mpr
        left
        have h1 := hZ (s : ℝ)
        simp only [Complex.neg_re, Complex.sub_re]
        linarith
      · exact ((hcont.comp continuous_subtype_val).sub
          continuous_const).neg.continuousAt
    · intro s
      exact exp_arg_neg_add_pi (hne s)
  unfold winding
  rw [hreads.eval]
  have hγ : γ ((1 : I) : ℝ) = γ ((0 : I) : ℝ) := by
    show γ (1 : ℝ) = γ 0
    have h := hper 0
    simpa using h
  rw [hγ]
  simp

include hcont hper hinj in
/-- There are points arbitrarily far east with winding `0`:
east of the compact curve. -/
theorem exists_winding_eq_zero_east :
    ∃ F : ℂ, winding γ F = 0 ∧ ∀ t : ℝ, (γ t).re < F.re := by
  obtain ⟨a, ha, hmax⟩ := (isCompact_range hcont hper hinj).exists_isMaxOn
    ⟨γ 0, 0, rfl⟩ (Complex.continuous_re.continuousOn)
  refine ⟨(a.re + 1 : ℝ), ?_, ?_⟩
  · apply winding_eq_zero_of_re_gt hcont hper
    intro t
    have h1 : (γ t).re ≤ a.re := hmax ⟨t, rfl⟩
    simp only [Complex.ofReal_re]
    linarith
  · intro t
    have h1 : (γ t).re ≤ a.re := hmax ⟨t, rfl⟩
    simp only [Complex.ofReal_re]
    linarith

include hcont hper hinj in
/-- A point of nonzero winding produces points of the same
winding arbitrarily close to the curve: follow the segment
to a far eastern point of winding `0` up to its first
crossing of the curve. -/
theorem exists_winding_near_range {Z₀ : ℂ} (hZ₀ : Z₀ ∉ range γ)
    (hw₀ : winding γ Z₀ ≠ 0) :
    ∃ a ∈ range γ, ∀ ε > 0, ∃ Z ∉ range γ,
      dist Z a < ε ∧ winding γ Z = winding γ Z₀ := by
  obtain ⟨F, hwF, -⟩ := exists_winding_eq_zero_east hcont hper hinj
  set seg : ℝ → ℂ := fun t => (1 - t) • Z₀ + t • F with hseg
  have hsegcont : Continuous seg := by fun_prop
  have hseg0 : seg 0 = Z₀ := by simp [seg]
  have hseg1 : seg 1 = F := by simp [seg]
  -- The segment must meet the curve, else winding is constant.
  have hmeet : ∃ t ∈ Icc (0 : ℝ) 1, seg t ∈ range γ := by
    by_contra hno
    push_neg at hno
    have h := winding_eq_on_segment hcont hper hinj
      (Z := Z₀) (W := F) (fun t ht => hno t ht)
    rw [hwF] at h
    exact hw₀ h
  -- First crossing time.
  set S : Set ℝ := Icc 0 1 ∩ seg ⁻¹' range γ with hS
  have hScompact : IsCompact S :=
    isCompact_Icc.inter_right
      ((isClosed_range hcont hper hinj).preimage hsegcont)
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hmem⟩ := hmeet
    exact ⟨t, ht, hmem⟩
  obtain ⟨tstar, htstar, hleast⟩ := hScompact.exists_isLeast hSne
  have htstar01 : tstar ∈ Icc (0 : ℝ) 1 := htstar.1
  have htstarpos : 0 < tstar := by
    rcases htstar01.1.eq_or_lt with h | h
    · exfalso
      apply hZ₀
      have : seg tstar ∈ range γ := htstar.2
      rw [← h, hseg0] at this
      exact this
    · exact h
  refine ⟨seg tstar, htstar.2, fun ε hε => ?_⟩
  -- Points just before the first crossing.
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp
    hsegcont.continuousAt ε hε
  obtain ⟨t, ht0, ht1, htclose⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < tstar ∧
      dist (seg t) (seg tstar) < ε := by
    obtain ⟨t, ht⟩ := exists_between
      (show max 0 (tstar - δ) < tstar from by
        apply max_lt htstarpos
        linarith)
    refine ⟨t, le_trans (le_max_left 0 _) ht.1.le, ht.2, ?_⟩
    apply hδ'
    have h2 : tstar - δ < t := lt_of_le_of_lt (le_max_right 0 _) ht.1
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.2]
  have htnotmem : seg t ∉ range γ := by
    intro hmem
    have htS : t ∈ S := ⟨⟨ht0, le_trans ht1.le htstar01.2⟩, hmem⟩
    exact absurd (hleast htS) (not_le.mpr ht1)
  refine ⟨seg t, htnotmem, htclose, ?_⟩
  -- Winding along the segment up to `t` is still `1`.
  have havoid : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • Z₀ + s • seg t ∉ range γ := by
    intro s hs hmem
    have heq : (1 - s) • Z₀ + s • seg t = seg (s * t) := by
      simp only [seg]
      module
    rw [heq] at hmem
    have hst : s * t < tstar := by
      rcases hs.2.eq_or_lt with h | h
      · rw [h, one_mul]; exact ht1
      · calc s * t ≤ 1 * t := by
              apply mul_le_mul_of_nonneg_right hs.2 ht0
          _ = t := one_mul t
          _ < tstar := ht1
    have hstS : s * t ∈ S :=
      ⟨⟨mul_nonneg hs.1 ht0, le_trans hst.le htstar01.2⟩, hmem⟩
    exact absurd (hleast hstS) (not_le.mpr hst)
  have h := winding_eq_on_segment hcont hper hinj havoid
  exact h.symm

include hcont hper hinj in
/-- A winding-`1` point produces winding-`1` points
arbitrarily close to the curve. -/
theorem exists_winding_one_near_range
    (h1 : ∃ Z ∉ range γ, winding γ Z = 1) :
    ∃ a ∈ range γ, ∀ ε > 0, ∃ Z ∉ range γ,
      dist Z a < ε ∧ winding γ Z = 1 := by
  obtain ⟨Z₀, hZ₀, hw₀⟩ := h1
  obtain ⟨a, ha, hnear⟩ := exists_winding_near_range hcont hper hinj hZ₀
    (by rw [hw₀]; norm_num)
  refine ⟨a, ha, fun ε hε => ?_⟩
  obtain ⟨Z, hZ, hdist, hw⟩ := hnear ε hε
  exact ⟨Z, hZ, hdist, by rw [hw, hw₀]⟩

end SegmentConstancy

/-- The local winding sign hypothesis: near every curve
point, winding off the curve takes only the values `0` and
the chord degree.  This is the Jordan-arc separation
content of the sign identification. -/
def LocalWindingSign (γ : ℝ → ℂ) : Prop :=
  ∀ a ∈ range γ, ∃ ε > 0, ∀ Z ∉ range γ, dist Z a < ε →
    winding γ Z = 0 ∨ winding γ Z = chordDeg γ (1 / 2)

section SignFromLocal
variable (hcont : Continuous γ) (hper : Function.Periodic γ 1)
  (hinj : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)

include hcont hper hinj in
/-- The sign identification follows from the local winding
sign hypothesis: winding-`1` points approach the curve, so
near the curve the value `1` must be the chord degree. -/
theorem chordDegreeOne_of_localWindingSign
    (hlocal : LocalWindingSign γ)
    (h1 : ∃ Z ∉ range γ, winding γ Z = 1) :
    ChordDegreeOne γ := by
  obtain ⟨a, ha, hnear⟩ := exists_winding_one_near_range hcont hper hinj h1
  obtain ⟨ε, hε, hε'⟩ := hlocal a ha
  obtain ⟨Z, hZ, hdist, hw⟩ := hnear ε hε
  rcases hε' Z hZ hdist with h | h
  · rw [hw] at h
    norm_num at h
  · rw [hw] at h
    intro δ hδ
    rw [chordDeg_const hcont hper hinj hδ, ← h]

include hcont hper hinj in
/-- The dichotomy form: under the winding dichotomy and the
local sign hypothesis, a winding-`1` point forces chord
degree `1`.  (The dichotomy is not needed for the
implication; it is the form in which the bundle presents
the hypothesis.) -/
theorem chordDegreeOne_of_dichotomy_localWindingSign
    (_hdich : WindingDichotomy γ)
    (hlocal : LocalWindingSign γ)
    (h1 : ∃ Z ∉ range γ, winding γ Z = 1) :
    ChordDegreeOne γ :=
  chordDegreeOne_of_localWindingSign hcont hper hinj hlocal h1

include hcont hper hinj in
/-- The local hypothesis is not vacuous: the two lifts imply
it, via the dichotomy (winding `0` or `1` everywhere off
the curve) and chord degree `1`. -/
theorem localWindingSign_of_twoLifts (L : TwoLifts γ) :
    LocalWindingSign γ := by
  intro a _
  refine ⟨1, one_pos, fun Z hZ _ => ?_⟩
  rcases windingDichotomy_of_twoLifts hcont hper hinj L Z hZ with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rw [h, chordDeg_eq_one_of_twoLifts hcont hper hinj L
      (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)]

include hcont hper hinj in
/-- Contrapositive form: chord degree `-1` plus the local
sign hypothesis excludes winding `1` everywhere off the
curve. -/
theorem winding_ne_one_of_chordDeg_neg_one
    (hlocal : LocalWindingSign γ)
    (hneg : chordDeg γ (1 / 2) = -1) :
    ∀ Z ∉ range γ, winding γ Z ≠ 1 := by
  intro Z hZ hw
  have h1 := chordDegreeOne_of_localWindingSign hcont hper hinj hlocal
    ⟨Z, hZ, hw⟩
  have h2 := h1 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hneg] at h2
  norm_num at h2

include hcont hper hinj in
/-- The local hypothesis globalizes: every winding value off
the curve is `0` or the chord degree.  A point of nonzero
winding has points of the same winding arbitrarily close to
the curve, where the local hypothesis applies. -/
theorem winding_eq_zero_or_chordDeg_of_localWindingSign
    (hlocal : LocalWindingSign γ) :
    ∀ Z ∉ range γ, winding γ Z = 0 ∨
      winding γ Z = chordDeg γ (1 / 2) := by
  intro Z hZ
  by_cases hw : winding γ Z = 0
  · exact Or.inl hw
  · obtain ⟨a, ha, hnear⟩ :=
      exists_winding_near_range hcont hper hinj hZ hw
    obtain ⟨ε, hε, hε'⟩ := hlocal a ha
    obtain ⟨W, hW, hdist, hwW⟩ := hnear ε hε
    rcases hε' W hW hdist with h | h
    · exact absurd (hwW.symm.trans h) hw
    · exact Or.inr (hwW.symm.trans h)

include hcont hper hinj in
/-- Exact strength at chord degree `1`: the local sign
hypothesis is equivalent to the winding dichotomy. -/
theorem localWindingSign_iff_dichotomy_of_chordDeg_eq_one
    (hm : chordDeg γ (1 / 2) = 1) :
    LocalWindingSign γ ↔ WindingDichotomy γ := by
  constructor
  · intro hlocal Z hZ
    rcases winding_eq_zero_or_chordDeg_of_localWindingSign
        hcont hper hinj hlocal Z hZ with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans hm)
  · intro hdich a _
    refine ⟨1, one_pos, fun Z hZ _ => ?_⟩
    rcases hdich Z hZ with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans hm.symm)

end SignFromLocal

end SquarePeg.SignIdentification
end
