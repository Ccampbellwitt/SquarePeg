import SquarePeg.TipRecords

/-!
# Height records at a tip with two graph arms

Each arm may have its own direction of strict projection. A separate
coordinate frame measures height relative to the tip. A horizontal
long side would force the same pair of ordinates on two vertical
chords farther apart than their length. Excluding this repetition
leaves a continuous nonzero height difference on the rectangles.
First hits of height levels on the two arms give it opposite signs.

The argument allows three rectangle vertices on one arm. It requires
no slope bound and no regularity beyond continuity of the curve.
-/

noncomputable section
namespace SquarePeg.RecordTip
open Set Real InvariantFour ShortRectangles TipPatch TipRecords

variable {γ : ℝ → ℂ} {t r : ℝ} {w : ℂ}

/-- In coordinates given by multiplication by `w`, equal pairs of
ordinates may recur only at horizontal separation at most their gap. -/
def ShortRepeats (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) : Prop :=
  ∀ a ∈ Ioo (t-r) t, ∀ b ∈ Ioo (t-r) t,
    ∀ d ∈ Ioo t (t+r), ∀ c ∈ Ioo t (t+r),
      (w * γ a).re = (w * γ c).re → (w * γ b).re = (w * γ d).re →
      (w * γ a).im = (w * γ b).im → (w * γ d).im = (w * γ c).im →
      |(w * γ a).re - (w * γ b).re| ≤ (w * γ a).im - (w * γ c).im

/-- Two graph arms lying strictly on opposite sides of a line through
the tip. The two strict projections need not use the same axis as
each other or as the line separating the arms. -/
def Graphs (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ w : ℂ, w ≠ 0 ∧
    (∃ u : ℂ, StrictMonoOn (fun s => (u * γ s).re) (Icc (t-r) t)) ∧
    (∃ v : ℂ, StrictMonoOn (fun s => (v * γ s).re) (Icc t (t+r))) ∧
    (∀ s ∈ Ioo (t-r) t, (w * γ t).im < (w * γ s).im) ∧
    (∀ s ∈ Ioo t (t+r), (w * γ s).im < (w * γ t).im) ∧
    ShortRepeats γ t r w

/-- A common outward abscissa suffices whenever some function of
the two ordinates determines that abscissa. For example the function
can be subtraction when the graph separation is strictly increasing,
or addition when the midpoint ordinate is strictly monotone. -/
theorem graphs_of_injective_statistic {α : Type*} {measure : ℝ → ℝ → α}
    {profile : ℝ → α} (hr : 0 < r) (hw : w ≠ 0)
    (hx : StrictAntiOn (fun s => (w * γ s).re) (Icc (t-r) t))
    (hx' : StrictMonoOn (fun s => (w * γ s).re) (Icc t (t+r)))
    (hy : ∀ s ∈ Ioo (t-r) t, (w * γ t).im < (w * γ s).im)
    (hy' : ∀ s ∈ Ioo t (t+r), (w * γ s).im < (w * γ t).im)
    (values : ∀ a ∈ Ioo (t-r) t, ∀ c ∈ Ioo t (t+r),
      (w * γ a).re = (w * γ c).re →
      profile (w * γ a).re = measure (w * γ a).im (w * γ c).im)
    (inj : InjOn profile ((fun s => (w * γ s).re) '' Ioo (t-r) t)) :
    Graphs γ t := by
  refine ⟨r,hr,w,hw,⟨-w,?_⟩,⟨w,hx'⟩,hy,hy',?_⟩
  · intro a ha b hb h
    simpa only [neg_mul, Complex.neg_re, neg_lt_neg_iff] using hx ha hb h
  intro a ha b hb d hd c hc xac xbd yab ydc
  have e : profile (w * γ a).re = profile (w * γ b).re := by
    rw [values a ha c hc xac, values b hb d hd xbd, yab, ydc]
  have ab := inj (show (w * γ a).re ∈ (fun s => (w * γ s).re) '' Ioo (t-r) t from
    ⟨a,ha,rfl⟩) (show (w * γ b).re ∈ (fun s => (w * γ s).re) '' Ioo (t-r) t from
    ⟨b,hb,rfl⟩) e
  rw [ab, sub_self, abs_zero]
  exact sub_nonneg.mpr ((hy' c hc).trans (hy a ha)).le

private theorem straddles
    {u v : ℂ}
    (hl : StrictMonoOn (fun s => (u * γ s).re) (Icc (t-r) t))
    (hr : StrictMonoOn (fun s => (v * γ s).re) (Icc t (t+r))) :
    Straddles γ t r := by
  rintro a b d c ha hc ⟨hab,hbd,hdc,_,hm,_⟩
  constructor
  · by_contra! he
    have e := congrArg (fun z => (v * z).re) hm
    simp only [mul_add, Complex.add_re] at e
    have ab := hr ⟨he, by linarith⟩ ⟨by linarith, by linarith⟩ hab
    have dc := hr ⟨by linarith, by linarith⟩ ⟨by linarith, hc.le⟩ hdc
    exact (add_lt_add ab dc).ne e.symm
  · by_contra! he
    have e := congrArg (fun z => (u * z).re) hm
    simp only [mul_add, Complex.add_re] at e
    have ab := hl ⟨ha.le, by linarith⟩ ⟨by linarith, by linarith⟩ hab
    have dc := hl ⟨by linarith, by linarith⟩ ⟨by linarith, he⟩ hdc
    exact (add_lt_add ab dc).ne e.symm

/-- Multiplication by a nonzero complex number preserves the strict
side comparison and the orthogonality needed in the horizontal case. -/
private theorem horizontal {A B D C : ℂ} (hw : w ≠ 0)
    (hm : B+C = A+D) (hl : Long ((A,B),(D,C)))
    (he : (w * A).im = (w * B).im) :
    (w * A).re = (w * C).re ∧ (w * B).re = (w * D).re ∧
    (w * D).im = (w * C).im ∧
    (w * A).im - (w * C).im < |(w * A).re - (w * B).re| := by
  obtain ⟨hlen,hperp⟩ := long_geometry hm hl
  have hn : ‖w * D - w * B‖ < ‖w * B - w * A‖ := by
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hlen (norm_pos_iff.mpr hw)
  have hp : (w * B - w * A).re * (w * D - w * B).re +
      (w * B - w * A).im * (w * D - w * B).im = 0 := by
    rw [← mul_sub, ← mul_sub]
    simp only [Complex.mul_re, Complex.mul_im]
    linear_combination (w.re ^ 2 + w.im ^ 2) * hperp
  have hnz : (w * B).re ≠ (w * A).re := by
    intro h
    rw [Complex.ext h he.symm, sub_self, norm_zero] at hn
    exact (not_lt.mpr (norm_nonneg _)) hn
  simp only [Complex.sub_re, Complex.sub_im, he, sub_self, zero_mul, add_zero] at hp
  have hd := (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hnz))).symm
  have h₁ := congrArg (fun z => (w * z).re) hm
  have h₂ := congrArg (fun z => (w * z).im) hm
  simp only [mul_add, Complex.add_re, Complex.add_im] at h₁ h₂
  have hc : (w * D).im = (w * C).im := by linarith only [h₂,he]
  refine ⟨by linarith only [h₁,hd], hd, hc, ?_⟩
  have hs := pow_lt_pow_left₀ hn (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, he, hd, hc] at hs
  apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
  rw [sq_abs,he,hd]
  nlinarith only [hs]

private theorem nonzero (hw : w ≠ 0) (hs : Straddles γ t r)
    (hl : ∀ s ∈ Ioo (t-r) t, (w * γ t).im < (w * γ s).im)
    (hr : ∀ s ∈ Ioo t (t+r), (w * γ s).im < (w * γ t).im)
    (hn : ShortRepeats γ t r w) :
    ∀ q ∈ Rects γ t r, (w * q.1.1).im - (w * q.1.2).im ≠ 0 := by
  rintro _ ⟨a,b,d,c,ha,hc,h,rfl⟩ e
  obtain ⟨hat,htc⟩ := hs a b d c ha hc h
  obtain ⟨hab,hbd,hdc,_,hm,hg⟩ := h
  have he : (w * γ a).im = (w * γ b).im := sub_eq_zero.mp e
  obtain ⟨xac,xbd,ydc,hwid⟩ := horizontal hw hm hg he
  have au := hl a ⟨ha,hat⟩
  have cl := hr c ⟨htc,hc⟩
  have hb : b < t := by
    rcases lt_trichotomy b t with h|h|h
    · exact h
    · subst b; exact (au.ne he.symm).elim
    · exact False.elim (by linarith only [au,he,hr b ⟨h,by linarith⟩])
  have hd : t < d := by
    rcases lt_trichotomy t d with h|h|h
    · exact h
    · subst d; exact (cl.ne ydc.symm).elim
    · exact False.elim (by linarith only [cl,ydc,hl d ⟨by linarith,h⟩])
  exact (not_le.mpr hwid) (hn a ⟨ha,hat⟩ b ⟨ha.trans hab,hb⟩ d ⟨hd,hdc.trans hc⟩
    c ⟨htc,hc⟩ xac xbd he ydc)

/-- On each side of a strict sign change, take the closest point
to the tip attaining a chosen level or going beyond it. -/
private theorem records_for_height {y : ℝ → ℝ} (hy : Continuous y)
    (hr : 0 < r)
    (hl : ∀ s ∈ Ioo (t-r) t, y t < y s)
    (hu : ∀ s ∈ Ioo t (t+r), y s < y t)
    {η : ℝ} (he : 0 < η) :
    ∃ u ∈ Ioo (t-η) t, ∃ v ∈ Ioo t (t+η),
      (∀ b ∈ Ioo u (t+r), y b < y u) ∧
      (∀ d ∈ Ioo (t-r) v, y v < y d) := by
  obtain ⟨s,hs,hm⟩ := exists_between (lt_min hr he)
  obtain ⟨hsr,hse⟩ := lt_min_iff.mp hm
  have h₁ := hl (t-s) ⟨by linarith,by linarith⟩
  have h₂ := hu (t+s) ⟨by linarith,by linarith⟩
  have cl : IsClosed {x | y (t-s) ≤ y x} := isClosed_le continuous_const hy
  have cr : IsClosed {x | y x ≤ y (t+s)} := isClosed_le hy continuous_const
  obtain ⟨u,⟨⟨ul,ur⟩,uy⟩,last⟩ := (isCompact_Icc.inter_right cl).exists_isGreatest
    (s := Icc (t-s) t ∩ {x | y (t-s) ≤ y x})
    ⟨t-s,⟨le_rfl,by linarith⟩,show y (t-s) ≤ y (t-s) from le_rfl⟩
  obtain ⟨v,⟨⟨vl,vr⟩,vy⟩,first⟩ := (isCompact_Icc.inter_right cr).exists_isLeast
    (s := Icc t (t+s) ∩ {x | y x ≤ y (t+s)})
    ⟨t+s,⟨by linarith,le_rfl⟩,show y (t+s) ≤ y (t+s) from le_rfl⟩
  change y (t-s) ≤ y u at uy
  change y v ≤ y (t+s) at vy
  have ut := h₁.trans_le uy
  have vt := vy.trans_lt h₂
  refine ⟨u, ⟨by linarith, ur.lt_of_ne (fun h => ut.ne (congrArg y h.symm))⟩,
    v, ⟨vl.lt_of_ne (fun h => vt.ne (congrArg y h.symm)), by linarith⟩, ?_, ?_⟩
  · rintro b ⟨ub,br⟩
    rcases le_or_gt b t with h|h
    · by_contra! hb
      exact (not_le.mpr ub) (last (show b ∈ Icc (t-s) t ∩ {x | y (t-s) ≤ y x} from
        ⟨⟨ul.trans ub.le,h⟩,uy.trans hb⟩))
    · exact (hu b ⟨h,br⟩).trans ut
  · rintro d ⟨dl,dv⟩
    rcases le_or_gt t d with h|h
    · by_contra! hd
      exact (not_le.mpr dv) (first (show d ∈ Icc t (t+s) ∩ {x | y x ≤ y (t+s)} from
        ⟨⟨h,dv.le.trans vr⟩,hd.trans vy⟩))
    · exact vt.trans (hl d ⟨dl,h⟩)

/-- The same patch straddles the tip and supports records of opposite
sign at arbitrarily near first and last vertices. -/
theorem records (hc : Continuous γ) (hg : Graphs γ t) :
    ∃ r : ℝ, 0 < r ∧ Straddles γ t r ∧ Records γ t r := by
  obtain ⟨r,hr,w,hw,⟨u,hu⟩,⟨v,hv⟩,hl,hh,hn⟩ := hg
  have hs := straddles hu hv
  refine ⟨r,hr,hs,fun q => (w * q.1.1).im - (w * q.1.2).im,by fun_prop,
    nonzero hw hs hl hh hn,?_⟩
  intro η he
  obtain ⟨a,ha,c,hc',h₁,h₂⟩ := records_for_height
    (y := fun s => (w * γ s).im) (by fun_prop) hr hl hh he
  refine ⟨a,ha,c,hc',?_,?_⟩
  · rintro b d C _ hC ⟨hab,hbd,hdc,_⟩
    exact sub_pos.mpr (h₁ b ⟨hab,hbd.trans (hdc.trans hC)⟩)
  · rintro A b d hA _ ⟨hab,hbd,hdc,_,hm,_⟩
    have h := h₂ d ⟨hA.trans (hab.trans hbd),hdc⟩
    have e := congrArg (fun z => (w * z).im) hm
    simp only [mul_add, Complex.add_im] at e
    change (w * γ A).im - (w * γ b).im < 0
    linarith only [e,h]

end SquarePeg.RecordTip
end
