import SquarePeg.TerminalSweep

/-!
# Rays from observers swept by a positive short label

A full turn on an actual earlier subarc meets every ray. On a whole
interval of such observers, the hits can be taken before the entire
interval. This uses a maximum on one closed line fiber, without any
generic position or a continuous choice of intersections.
-/

noncomputable section
namespace SquarePeg.TerminalRays
open Mirror AlignedIncidence Real Set
open scoped unitInterval

/-- The open ray from z in direction 1/e, in rotated and scaled coordinates. -/
def Ahead (e z w : ℂ) : Prop :=
  (e * z).im = (e * w).im ∧ (e * z).re < (e * w).re

theorem Ahead.trans {e x y z : ℂ} (h : Ahead e x y) (g : Ahead e y z) :
    Ahead e x z := ⟨h.1.trans g.1, h.2.trans g.2⟩

/-- The hit occurs on the given path itself, without its closing chord. -/
theorem full_turn_hits_ray {w : I → ℂ} {e z : ℂ} (he : e ≠ 0)
    (hw : Clear (fun s => w s - z)) (ht : 2 * π ≤ change (fun s => w s - z)) :
    ∃ s, Ahead e z (w s) := by
  by_contra! h
  let u : I → ℂ := fun s => -e * (w s - z)
  have hu : Continuous u := continuous_const.mul hw.1
  have hs (s : I) : u s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : (u s).im = 0
    · left
      have hr : (u s).re ≠ 0 := by
        intro heq
        exact (mul_ne_zero (neg_ne_zero.mpr he) (hw.2 s)) (Complex.ext heq hi)
      apply lt_of_le_of_ne _ (Ne.symm hr)
      by_contra! hn
      have hsub : u s = e * z - e * w s := by unfold u; ring
      rw [hsub, Complex.sub_im] at hi
      rw [hsub, Complex.sub_re] at hn
      exact h s ⟨sub_eq_zero.mp hi, sub_neg.mp hn⟩
    · exact Or.inr hi
  have ha : Continuous (fun s => Complex.arg (u s)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (Complex.continuousAt_arg (hs s)).comp hu.continuousAt
  have hread : Reads u (fun s => Complex.arg (u s)) := ⟨ha, fun _ => rfl⟩
  have hi : change u = change (fun s => w s - z) :=
    SupportLabel.change_mul_const (neg_ne_zero.mpr he) hw
  rw [← hi, hread.eval] at ht
  linarith [Complex.arg_le_pi (u 1), Complex.neg_pi_lt_arg (u 0)]

variable {γ : ℝ → ℂ} {e : ℂ} {a c d s : ℝ}

def EarlierHit (γ : ℝ → ℂ) (e : ℂ) (a y : ℝ) : Prop :=
  ∃ t ∈ Icc a y, Ahead e (γ y) (γ t)

/-- The rightmost hit on one closed line fiber has no earlier hit
in the same direction, even for a non-discrete set of intersections. -/
theorem farthest_earlier (hc : Continuous γ) {y : ℝ}
    (hy : EarlierHit γ e a y) :
    ∃ t ∈ Icc a y, Ahead e (γ y) (γ t) ∧ ¬ EarlierHit γ e a t := by
  obtain ⟨u,hu,huy⟩ := hy
  let f : ℝ → ℂ := fun z => e * γ z
  have hf : Continuous f := continuous_const.mul hc
  let K := Icc a y ∩ {z | (e * γ y).im = (f z).im}
  have hk : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_eq continuous_const (Complex.continuous_im.comp hf))
  have hku : u ∈ K := ⟨hu, huy.1⟩
  obtain ⟨t, ht, hm⟩ := hk.exists_isMaxOn ⟨u,hku⟩
    (Complex.continuous_re.comp hf).continuousOn
  have hyt : Ahead e (γ y) (γ t) := ⟨ht.2, huy.2.trans_le (hm hku)⟩
  refine ⟨t, ht.1, hyt, ?_⟩
  rintro ⟨v, hv, hv'⟩
  exact (not_lt.mpr (hm (show v ∈ K from
    ⟨⟨hv.1, hv.2.trans ht.1.2⟩, hyt.1.trans hv'.1⟩))) hv'.2

/-- Every observer between c and d has a ray hit strictly before c,
even if there are infinitely many hits between c and the observer. -/
theorem escape_interval (hc : Continuous γ) {y : ℝ}
    (h : ∀ z ∈ Icc c d, EarlierHit γ e a z) (hy : y ∈ Icc c d) :
    ∃ t ∈ Ico a c, Ahead e (γ y) (γ t) := by
  obtain ⟨t,ht,hty,hn⟩ := farthest_earlier hc (h y hy)
  exact ⟨t, ⟨ht.1, lt_of_not_ge fun g => hn (h t ⟨g,ht.2.trans hy.2⟩)⟩, hty⟩

/-- Open left endpoint version. A ray may hit the endpoint itself. -/
theorem escape_open (hc : Continuous γ) {y : ℝ}
    (h : ∀ z ∈ Ioc c d, EarlierHit γ e a z) (hy : y ∈ Ioc c d) :
    ∃ t ∈ Icc a c, Ahead e (γ y) (γ t) := by
  obtain ⟨t,ht,hty,hn⟩ := farthest_earlier hc (h y hy)
  exact ⟨t, ⟨ht.1, le_of_not_gt fun g => hn (h t ⟨g,ht.2.trans hy.2⟩)⟩, hty⟩

/-- If every observer just after s sees an earlier hit, every point
on a ray out of s in this swept interval forces a hit *before* s.
Maximize on the closed line fiber to avoid a first-hit assumption. -/
theorem return_before_site (hc : Continuous γ)
    (h : ∀ y ∈ Ioc s d, EarlierHit γ e a y)
    {y : ℝ} (hy : y ∈ Ioc s d) (hy' : Ahead e (γ s) (γ y)) :
    ∃ t ∈ Ico a s, Ahead e (γ s) (γ t) := by
  let f : ℝ → ℂ := fun z => e * γ z
  have hf : Continuous f := continuous_const.mul hc
  let K := Icc s y ∩ {z | (e * γ s).im = (f z).im}
  have hk : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_eq continuous_const (Complex.continuous_im.comp hf))
  have hky : y ∈ K := ⟨⟨hy.1.le, le_rfl⟩, hy'.1⟩
  obtain ⟨t, ht, hm⟩ := hk.exists_isMaxOn ⟨y,hky⟩
    (Complex.continuous_re.comp hf).continuousOn
  have hst : Ahead e (γ s) (γ t) := ⟨ht.2, hy'.2.trans_le (hm hky)⟩
  have hlt : s < t := lt_of_le_of_ne ht.1.1 (by
    rintro rfl
    exact (lt_irrefl _) hst.2)
  obtain ⟨v, hv, hv'⟩ := h t ⟨hlt, ht.1.2.trans hy.2⟩
  refine ⟨v, ⟨hv.1, ?_⟩, hst.trans hv'⟩
  by_contra! hn
  exact (not_lt.mpr (hm (show v ∈ K from
    ⟨⟨hn, hv.2.trans ht.1.2⟩, hst.1.trans hv'.1⟩))) hv'.2

/-- At a left-hand limit of observers, a fixed earlier compact subarc
still blocks the ray. Injectivity keeps the limiting hit off the observer. -/
theorem left_limit_hit (hc : Continuous γ) (he : e ≠ 0) (hcs : c < s)
    (hi : InjOn γ (Icc a s)) (h : ∀ y ∈ Ico c s, EarlierHit γ e a y) :
    ∃ t ∈ Icc a c, Ahead e (γ s) (γ t) := by
  let f : ℝ → ℂ := fun z => e * γ z
  have hf : Continuous f := continuous_const.mul hc
  let K := (Icc c s ×ˢ Icc a c) ∩ {p : ℝ × ℝ | (f p.1).im = (f p.2).im} ∩
    {p : ℝ × ℝ | (f p.1).re ≤ (f p.2).re}
  have hk : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (Complex.continuous_im.comp (hf.comp continuous_fst))
      (Complex.continuous_im.comp (hf.comp continuous_snd)))).inter_right
    (isClosed_le (Complex.continuous_re.comp (hf.comp continuous_fst))
      (Complex.continuous_re.comp (hf.comp continuous_snd)))
  have hs : Ico c s ⊆ Prod.fst '' K := by
    intro y hy
    obtain ⟨t,ht,hrt⟩ := escape_interval hc
      (fun z hz => h z ⟨hz.1, hz.2.trans_lt hy.2⟩) (right_mem_Icc.mpr hy.1)
    exact ⟨(y,t), ⟨⟨⟨⟨hy.1,hy.2.le⟩,⟨ht.1,ht.2.le⟩⟩,hrt.1⟩,hrt.2.le⟩, rfl⟩
  have hm := closure_minimal hs (hk.image continuous_fst).isClosed
  rw [closure_Ico hcs.ne] at hm
  obtain ⟨⟨_,t⟩, ⟨⟨⟨_,ht⟩,heq⟩,hle⟩, rfl⟩ := hm (right_mem_Icc.mpr hcs.le)
  refine ⟨t, ht, heq, lt_of_le_of_ne hle ?_⟩
  intro hr
  have heq' := hi (right_mem_Icc.mpr (ht.1.trans (ht.2.trans hcs.le)))
    ⟨ht.1,ht.2.trans hcs.le⟩ (mul_left_cancel₀ he (Complex.ext hr heq))
  exact (ht.2.trans_lt hcs).ne heq'.symm

/-- In a connected family, either the incoming arc already blocks the
chosen ray at the limiting parameter, or that ray is locally clear on
*both* arms. The latter alternative is a geometric condition at the site,
not a property of any single label. -/
theorem incoming_or_clear (hc : Continuous γ) (he : e ≠ 0) (has : a < s)
    (hi : InjOn γ (Icc a s)) {J : Set ℝ} (hj : IsPreconnected J)
    (hs : s ∈ closure J) (h : ∀ y ∈ J, EarlierHit γ e a y) :
    (∃ t ∈ Ico a s, Ahead e (γ s) (γ t)) ∨
    ∃ d > s, ∀ t ∈ Icc a d, ¬ Ahead e (γ s) (γ t) := by
  by_cases hmem : s ∈ J
  · obtain ⟨t, ht, hm⟩ := h s hmem
    exact Or.inl ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 (by
      rintro rfl; exact (lt_irrefl _) hm.2)⟩, hm⟩
  have between {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) : Icc x y ⊆ J := by
    simpa using hj.intermediate_value hx hy continuous_id.continuousOn
  obtain ⟨y,_,hy⟩ := mem_closure_iff.mp hs univ isOpen_univ (mem_univ s)
  rcases lt_trichotomy y s with hys|hys|hys
  · have hsweep : ∀ t ∈ Ico y s, EarlierHit γ e a t := by
      intro t ht
      obtain ⟨z, hz, hz'⟩ := (mem_closure_iff.mp hs (Ioi t) isOpen_Ioi ht.2)
      exact h t (between hy hz' ⟨ht.1, le_of_lt hz⟩)
    obtain ⟨t,ht,hh⟩ := left_limit_hit hc he hys hi hsweep
    exact Or.inl ⟨t, ⟨ht.1,ht.2.trans_lt hys⟩,hh⟩
  · exact (hmem (hys ▸ hy)).elim
  · have hsweep : ∀ t ∈ Ioc s y, EarlierHit γ e a t := by
      intro t ht
      obtain ⟨z,hz,hz'⟩ := (mem_closure_iff.mp hs (Iio t) isOpen_Iio ht.1)
      exact h t (between hz' hy ⟨le_of_lt hz, ht.2⟩)
    by_cases hex : ∃ t ∈ Ico a s, Ahead e (γ s) (γ t)
    · exact Or.inl hex
    right
    refine ⟨y,hys,?_⟩
    intro t ht hhit
    rcases lt_trichotomy t s with hts|hts|hts
    · exact hex ⟨t,⟨ht.1,hts⟩,hhit⟩
    · subst t; exact (lt_irrefl _) hhit.2
    · exact hex (return_before_site hc hsweep ⟨hts,ht.2⟩ hhit)

/-- If a ray is met arbitrarily near the site on the two-arm arc, then it
must already be met on the incoming arm. Each full turn can be on its own
earlier subarc. The two-arm visibility premise remains geometric input. -/
theorem incoming_of_full_turns (hc : Continuous γ) (he : e ≠ 0) (has : a < s)
    (hi : InjOn γ (Icc a s)) {J : Set ℝ} (hj : IsPreconnected J)
    (hs : s ∈ closure J)
    (ht : ∀ y ∈ J, ∃ w : I → ℂ, range w ⊆ γ '' Icc a y ∧
      Clear (fun t => w t - γ y) ∧ 2 * π ≤ change (fun t => w t - γ y))
    (hr : ∀ d > s, ∃ t ∈ Icc a d, Ahead e (γ s) (γ t)) :
    ∃ t ∈ Ico a s, Ahead e (γ s) (γ t) := by
  have hp (y : ℝ) (hy : y ∈ J) : EarlierHit γ e a y := by
    obtain ⟨w,hw,hwc,hw'⟩ := ht y hy
    obtain ⟨t,hht⟩ := full_turn_hits_ray he hwc hw'
    obtain ⟨z,hz,hzw⟩ := hw (mem_range_self t)
    exact ⟨z,hz,hzw.symm ▸ hht⟩
  rcases incoming_or_clear hc he has hi hj hs hp with h | ⟨d,hd,hn⟩
  · exact h
  · obtain ⟨t,ht',hh⟩ := hr d hd
    exact (hn t ht' hh).elim

end SquarePeg.TerminalRays
