import SquarePeg.PairedDepthsPlacement

/-! Exclusion of extra negative turns.  Angles in this file are in units π/4. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g : ℝ → ℝ} {t x y D E : ℝ}

theorem shift_order (lip : ∀ u v, |f u - f v| ≤ |u-v|)
    (e : y < x)
    (d₁ : armShift f t y E = 0) (d₂ : armShift f t x D = 0)
    (a₁ : axisGap f g t y E = 0) (a₂ : axisGap f g t x D = 0) :
    D < E := by
  unfold axisGap at a₁ a₂
  unfold armShift at d₁ d₂
  by_contra! h
  rcases h.eq_or_lt with eq|lt
  · subst E; linarith
  have b := (abs_le.mp (lip (y-E) (x-D))).2
  rcases le_total (y-E) (x-D) with u|u
  · rw [abs_of_nonpos (sub_nonpos.mpr u)] at b
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr u)] at b
  linarith

theorem vertical_at_zero (d : armShift f t x D = 0)
    (a : axisGap f g t x D = 0) :
    endGap f g t x D = g t + D - g x := by
  unfold armShift at d
  unfold axisGap at a
  unfold endGap
  linarith

theorem record_conflict (lip : ∀ u v, |f u - f v| ≤ |u-v|)
    (e : y < x) (best : g y ≤ g x)
    (d₁ : armShift f t y E = 0) (d₂ : armShift f t x D = 0)
    (a₁ : axisGap f g t y E = 0) (a₂ : axisGap f g t x D = 0)
    (south : endGap f g t y E < 0) (north : 0 < endGap f g t x D) : False := by
  have h := shift_order lip e d₁ d₂ a₁ a₂
  rw [vertical_at_zero d₁ a₁] at south
  rw [vertical_at_zero d₂ a₂] at north
  linarith

theorem cone_record (hg : InCone g) (c : Continuous g) {z : ℝ} (p : 0 < z) :
    ∃ x ∈ Ioc 0 z, ∀ y ∈ Icc 0 x, g y ≤ g x := by
  obtain ⟨x,hx,recx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.le)
    c.continuousOn
  have xp : 0 < x := by
    by_contra! e
    have m : g z ≤ g x := recx (right_mem_Icc.mpr p.le)
    linarith [hg.1 x e,(hg.2 _ p).1]
  exact ⟨x,⟨xp,hx.2⟩,fun y ey => recx ⟨ey.1,ey.2.trans hx.2⟩⟩

/-- The lift has to visit north on a vertical line of record depth.
Following the other variable back gives an earlier south visit. -/
theorem negative_turn_impossible
    (hf : InCone f) (hg : InCone g)
    (lip : ∀ u v, |f u - f v| ≤ |u-v|)
    {σ : ℝ} (xp : 0 < x) (last : x ≤ σ)
    (best : ∀ y ∈ Icc 0 x, g y ≤ g x)
    (φ : ℝ → ℝ → ℝ)
    (vert : ContinuousOn (fun z => φ z x) (Icc x σ))
    (horiz : ∀ z ∈ Icc x σ, ContinuousOn (φ z) (Icc (-z) x))
    (start : ∀ z ∈ Icc x σ, 0 < φ z (-z))
    (finish : -6 < φ σ x)
    (north : ∀ z ∈ Icc x σ, φ z x = -6 →
      ∃ d, armShift f z x d = 0 ∧ axisGap f g z x d = 0 ∧ 0 < endGap f g z x d)
    (south : ∀ z ∈ Icc x σ, ∀ y ∈ Icc (-z) x, φ z y = -2 →
      ∃ d, armShift f z y d = 0 ∧ axisGap f g z y d = 0 ∧ endGap f g z y d < 0) :
    -6 < φ x x := by
  by_contra! lo
  obtain ⟨z,hz,n⟩ := intermediate_value_Icc last vert
    (show (-6:ℝ) ∈ Icc _ _ from ⟨lo,finish.le⟩)
  change φ z x = -6 at n
  have zp : 0 < z := xp.trans_le hz.1
  obtain ⟨y,hy,s⟩ := intermediate_value_Icc' (show -z ≤ x by linarith)
    (horiz z hz) (show (-2:ℝ) ∈ Icc _ _ from ⟨by linarith,by linarith [start z hz]⟩)
  have yx : y < x := lt_of_le_of_ne hy.2 (by intro i; subst y; linarith)
  obtain ⟨d,ds,da,dn⟩ := north z hz n
  obtain ⟨u,us,ua,un⟩ := south z hz y hy s
  have yp := (south_is_real hf hg zp us un.le).1
  exact record_conflict lip yx (best y ⟨yp.le,yx.le⟩) us ds ua da un dn

/-- External index bound plus the record estimate exclude every
nonzero terminal winding, using the eight reflected sectors. -/
theorem index_zero {k : ℤ} {I θ : ℝ}
    (endpoint : θ = -1 + 8*(k:ℝ))
    (recordBound : -6 < θ)
    (reflection : I = -5 + 8*(k:ℝ))
    (indexBound : I ≤ 1) : k = 0 := by
  have l : (-1:ℝ) < (k:ℝ) := by linarith
  have u : (k:ℝ) < 1 := by linarith
  have ll : (-1:ℤ) < k := by exact_mod_cast l
  have uu : k < 1 := by exact_mod_cast u
  omega

end SquarePeg.ArcReturn.PairedDepths
