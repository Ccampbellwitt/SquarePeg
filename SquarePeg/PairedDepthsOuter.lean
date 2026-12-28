import SquarePeg.PairedDepthsRecovery

/-! Algebra of the outer depth cut. The normal weight α is in [0,1]. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g : ℝ → ℝ} {s t h α : ℝ}

def leftChange (f : ℝ → ℝ) (s t h : ℝ) := f s - f (s-h) - (t-s)
def rightChange (g : ℝ → ℝ) (s t h : ℝ) := g t - g (t-h) + (t-s)
def tangentGap (f g : ℝ → ℝ) (s t h α : ℝ) :=
  -(1-α)*leftChange f s t h + α*rightChange g s t h

theorem tangent_formula (f g : ℝ → ℝ) (s t h α : ℝ) :
    tangentGap f g s t h α =
    armShift f t (t-h) (t-s) +
    α * (axisGap f g t (t-h) (t-s) + endGap f g t (t-h) (t-s)) := by
  unfold tangentGap leftChange rightChange armShift axisGap endGap
  rw [sub_sub_cancel,show t-h-(t-s) = s-h by ring]
  ring

theorem normal_split (inner : f (s-h)+g (t-h) = h)
    (crit : tangentGap f g s t h α = 0) :
    leftChange f s t h = α*(f s+g t-h) ∧
    rightChange g s t h = (1-α)*(f s+g t-h) := by
  unfold tangentGap leftChange rightChange at *
  constructor <;> linarith only [crit,inner,congrArg (fun v => α*v) inner]

theorem genuine_inner_depths (hf : InCone f) (hg : InCone g)
    (hp : 0 < h) (inner : f (s-h)+g (t-h) = h)
    (a : 0 ≤ leftChange f s t h) (b : 0 ≤ rightChange g s t h) :
    h < min s t := by
  unfold leftChange at a
  unfold rightChange at b
  apply lt_min
  · by_contra! n
    rw [hf.1 _ (by linarith)] at inner
    have xp : 0 < t-h := by
      by_contra! m
      rw [hg.1 _ m] at inner
      linarith
    have v : f s < h := by
      rcases le_or_gt s 0 with m|p
      · rw [hf.1 _ m]; exact hp
      exact ((hf.2 s p).2.trans_le n)
    linarith [(hg.2 _ xp).2,nonnegative_height hf (s-h)]
  · by_contra! n
    rw [hg.1 _ (by linarith)] at inner
    have rp : 0 < s-h := by
      by_contra! m
      rw [hf.1 _ m] at inner
      linarith
    have v : g t < h := by
      rcases le_or_gt t 0 with m|p
      · rw [hg.1 _ m]; exact hp
      exact ((hg.2 t p).2.trans_le n)
    linarith [(hf.2 _ rp).2,nonnegative_height hg (t-h)]

theorem outer_cut_geometry (hf : InCone f) (hg : InCone g)
    (hp : 0 < h) (an : 0 ≤ α) (ah : α ≤ 1)
    (inner : f (s-h)+g (t-h) = h) (outer : h < f s+g t)
    (crit : tangentGap f g s t h α = 0) :
    h < min s t ∧ 0 ≤ leftChange f s t h ∧ 0 ≤ rightChange g s t h := by
  obtain ⟨l,r⟩ := normal_split inner crit
  have a : 0 ≤ leftChange f s t h := l.symm ▸ mul_nonneg an (sub_nonneg.mpr outer.le)
  have b : 0 ≤ rightChange g s t h :=
    r.symm ▸ mul_nonneg (sub_nonneg.mpr ah) (sub_nonneg.mpr outer.le)
  exact ⟨genuine_inner_depths hf hg hp inner a b,a,b⟩

theorem bottom_right (hf : InCone f) (hg : InCone g) (_tn : 0 ≤ t) (sn : s ≤ 0)
    (st : s < t) (hn : 0 ≤ h) (an : 0 ≤ α) (ah : α ≤ 1) :
    0 < tangentGap f g s t h α := by
  have a : leftChange f s t h < 0 := by
    unfold leftChange
    rw [hf.1 s sn,hf.1 _ (by linarith)]
    linarith
  have b : 0 < rightChange g s t h := by
    unfold rightChange
    rcases le_or_gt (t-h) 0 with n|p
    · rw [hg.1 _ n]; linarith [nonnegative_height hg t]
    linarith [(hg.2 _ p).2,nonnegative_height hg t]
  unfold tangentGap
  rcases an.eq_or_lt with eq|p
  · rw [← eq]; linarith
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ah) a.le, mul_pos p b]

theorem bottom_left (hf : InCone f) (hg : InCone g) (sn : 0 ≤ s) (tn : t ≤ 0)
    (ts : t < s) (hn : 0 ≤ h) (an : 0 ≤ α) (ah : α ≤ 1) :
    tangentGap f g s t h α < 0 := by
  have b := bottom_right hg hf sn tn ts hn (sub_nonneg.mpr ah)
    (show 1-α ≤ 1 by linarith)
  unfold tangentGap leftChange rightChange at *
  linarith only [b]

end SquarePeg.ArcReturn.PairedDepths
