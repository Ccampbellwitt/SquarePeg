import SquarePeg.PairedDepthsRisePath
/-! The order restrictions for two simultaneous lifted levels require no
Lipschitz estimate. Each alternative contradicts a different record. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

def RecordAt (g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ z ∈ Icc 0 x, g z ≤ g x

theorem running_record {g : ℝ → ℝ} (cg : Continuous g)
    (zero : g 0 = 0) (pos : ∀ x : ℝ, 0 < x → 0 < g x) {S : ℝ} (sp : 0 < S) :
    ∃ u ∈ Ioc 0 S, RecordAt g u := by
  obtain ⟨u,hu,recU⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr sp.le) cg.continuousOn
  have up : 0 < u := by
    rcases hu.1.eq_or_lt with e | e
    · have a : g S ≤ g u := recU ⟨sp.le,le_rfl⟩
      rw [← e,zero] at a
      linarith [pos S sp]
    exact e
  exact ⟨u,⟨up,hu.2⟩,fun z hz => recU ⟨hz.1,hz.2.trans hu.2⟩⟩

variable {f g : ℝ → ℝ} {s₁ s₂ r₁ r₂ x₁ x₂ t : ℝ}

theorem double_level_data (p : s₁ < s₂)
    (c : armShift f t x₁ (t-s₁) = 0) (d : armShift f t x₂ (t-s₂) = 0)
    (e : axisGap f g t x₁ (t-s₁) = 0) (j : axisGap f g t x₂ (t-s₂) = 0)
    (south : endGap f g t x₁ (t-s₁) < 0)
    (north : 0 < endGap f g t x₂ (t-s₂))
    (a : r₁ = x₁-(t-s₁)) (b : r₂ = x₂-(t-s₂)) :
    0 < s₂-s₁ ∧ f s₂-f s₁ = x₁-x₂ ∧
    r₂-r₁ = (s₂-s₁)-(x₁-x₂) ∧
    f r₂-f r₁ = (s₂-s₁)+(x₁-x₂) ∧ g x₂+(s₂-s₁) < g x₁ := by
  rw [vertical_at_zero c e] at south
  rw [vertical_at_zero d j] at north
  unfold armShift at c d
  unfold axisGap at e j
  rw [sub_sub_cancel,← a] at c
  rw [sub_sub_cancel,← b] at d
  rw [sub_sub_cancel] at e j
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem three_record_obstructions (hf : InCone f) (hg : InCone g)
    {d : ℝ} (dp : 0 < d) (xp : 0 < x₁) (rp : 0 < r₁)
    (r : r₂-r₁ = d-(x₁-x₂))
    (heights : f r₂-f r₁ = d+(x₁-x₂))
    (strict : g x₂+d < g x₁) :
    (x₁-x₂ < 0 ∧ 0 < x₂ ∧ ¬ RecordAt g x₂) ∨
    (0 < x₁-x₂ ∧ x₁-x₂ < d ∧ 0 < x₂ ∧ ¬ RecordAt (fun z => z-g z) x₁) ∨
    (d < x₁-x₂ ∧ 0 < r₂ ∧ ¬ RecordAt f r₁) := by
  rcases lt_trichotomy (x₁-x₂) 0 with neg|zero|pos
  · refine Or.inl ⟨neg,by linarith,?_⟩
    intro recG
    linarith [recG x₁ ⟨xp.le,by linarith⟩]
  · rw [sub_eq_zero.mp zero] at strict
    linarith
  right
  rcases lt_trichotomy (x₁-x₂) d with small|eq|big
  · have high : x₁-g x₁ < x₂-g x₂ := by linarith
    have xp₂ : 0 < x₂ := by
      by_contra! n
      linarith [(hg.2 x₁ xp).2,hg.1 x₂ n]
    refine Or.inl ⟨pos,small,xp₂,?_⟩
    intro recH
    exact (not_le.mpr high) (recH x₂ ⟨xp₂.le,by linarith⟩)
  · have eqr : r₂ = r₁ := by linarith
    rw [eqr] at heights
    linarith
  have rp₂ : 0 < r₂ := by
    by_contra! n
    linarith [(hf.2 r₁ rp).1,hf.1 r₂ n]
  refine Or.inr ⟨big,rp₂,?_⟩
  intro recF
  linarith [recF r₂ ⟨rp₂.le,by linarith⟩]

theorem exact_positive_count {k : ℤ} (nonzero : k ≠ 0)
    (lo : 0 ≤ k) (hi : k ≤ 1) : k = 1 := by omega

end SquarePeg.ArcReturn.PairedDepths
