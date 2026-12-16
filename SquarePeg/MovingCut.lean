import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace SquarePeg.Exchange
open Set

/-- Cut at the first nonnegative value on the inner row from U' onwards.
The radius data alone suffice for the two arms. Only the residual needs
continuity. The extended prefix stays inside radius s+h. -/
theorem moving_cut (E F : ℝ → ℂ) (H : ℝ × ℝ → ℝ) (hc : Continuous H)
    {U V U' V' r s h : ℝ}
    (hu : 0 ≤ U') (hu' : U' < U) (hv : 0 ≤ V') (hv' : V' < V)
    (hh : 0 < h) (gap : 2*h < r-s)
    (eU : ‖E U‖ = r) (fV : ‖F V‖ = r)
    (eu : ‖E U'‖ = s) (fv : ‖F V'‖ = s)
    (e : ∀ u ∈ Icc 0 U', ‖E u‖ ≤ s)
    (f : ∀ v ∈ Icc 0 V', ‖F v‖ ≤ s)
    (axisE : ∀ u ∈ Icc 0 U, 0 ≤ H (u,0))
    (axisF : ∀ v ∈ Icc 0 V, 0 ≤ H (0,v))
    (short : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc 0 V, H (u,v) = 0 → ‖E u - F v‖ < h) :
    ∃ b : ℝ, U' ≤ b ∧ b < U ∧ s-h < ‖E b‖ ∧
      (∀ u ∈ Icc 0 b, ‖E u‖ ≤ s+h) ∧ 0 ≤ H (b,V') ∧
      (∀ u ∈ Ico U' b, H (u,V') < 0) ∧ (U' < b → H (b,V') = 0) ∧
      (∀ v ∈ Icc 0 V', 0 < H (U,v)) ∧
      (∀ u ∈ Icc 0 b, 0 < H (u,V)) := by
  have row (v : ℝ) : Continuous (fun u => H (u,v)) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have col (u : ℝ) : Continuous (fun v => H (u,v)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have outer (v : ℝ) (hpp : v ∈ Icc 0 V') : 0 < H (U,v) := by
    apply lt_of_not_ge
    intro hn
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hpp.1 (col U).continuousOn
      (show 0 ∈ Icc (H (U,v)) (H (U,0)) from
        ⟨hn,axisE U ⟨hu.trans hu'.le,le_rfl⟩⟩)
    have hw' : w ∈ Icc 0 V' := ⟨hw.1,hw.2.trans hpp.2⟩
    have hs := short U ⟨hu.trans hu'.le,le_rfl⟩ w ⟨hw.1,hw'.2.trans hv'.le⟩ he
    linarith [norm_sub_norm_le (E U) (F w),f w hw']
  let A := Icc U' U ∩ {u | 0 ≤ H (u,V')}
  have ca : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (row V'))
  obtain ⟨b,hb⟩ := ca.exists_isLeast ⟨U,⟨hu'.le,le_rfl⟩,(outer V' ⟨hv,le_rfl⟩).le⟩
  have lo : U' ≤ b := hb.1.1.1
  have hi : b ≤ U := hb.1.1.2
  have nn : 0 ≤ H (b,V') := hb.1.2
  have neg (u : ℝ) (ht : u ∈ Ico U' b) : H (u,V') < 0 := by
    apply lt_of_not_ge
    intro h
    exact not_le_of_gt ht.2 (hb.2 ⟨⟨ht.1,ht.2.le.trans hi⟩,h⟩)
  have zero (hlt : U' < b) : H (b,V') = 0 := by
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc hlt.le (row V').continuousOn
      (show 0 ∈ Icc (H (U',V')) (H (b,V')) from
        ⟨(neg U' ⟨le_rfl,hlt⟩).le,nn⟩)
    have eq : b = w := le_antisymm (hb.2 ⟨⟨hw.1,hw.2.trans hi⟩,le_of_eq he.symm⟩) hw.2
    rw [eq]
    exact he
  have lt : b < U := by
    apply hi.lt_of_ne
    rintro rfl
    exact (outer V' ⟨hv,le_rfl⟩).ne (zero hu').symm
  have low : s-h < ‖E b‖ := by
    rcases lo.eq_or_lt with eq | hlt
    · rw [← eq,eu]
      linarith
    · have hs := short b ⟨hu.trans lo,hi⟩ V' ⟨hv,hv'.le⟩ (zero hlt)
      linarith [(abs_le.mp (abs_norm_sub_norm_le (E b) (F V'))).1]
  have prefix_bound (u : ℝ) (ht : u ∈ Icc 0 b) : ‖E u‖ ≤ s+h := by
    rcases le_or_gt u U' with hl | hl
    · exact (e u ⟨ht.1,hl⟩).trans (le_add_of_nonneg_right hh.le)
    have hnon : H (u,V') ≤ 0 := by
      rcases ht.2.eq_or_lt with eq | hlt
      · subst u
        exact (zero hl).le
      · exact (neg u ⟨hl.le,hlt⟩).le
    have huU : u ∈ Icc 0 U := ⟨ht.1,ht.2.trans hi⟩
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hv (col u).continuousOn
      (show 0 ∈ Icc (H (u,V')) (H (u,0)) from ⟨hnon,axisE u huU⟩)
    have hs := short u huU w ⟨hw.1,hw.2.trans hv'.le⟩ he
    linarith [norm_sub_norm_le (E u) (F w),f w hw]
  refine ⟨b,lo,lt,low,prefix_bound,nn,neg,zero,outer,?_⟩
  intro u ht
  apply lt_of_not_ge
  intro hn
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' ht.1 (row V).continuousOn
    (show 0 ∈ Icc (H (u,V)) (H (0,V)) from ⟨hn,axisF V ⟨hv.trans hv'.le,le_rfl⟩⟩)
  have hw' : w ∈ Icc 0 b := ⟨hw.1,hw.2.trans ht.2⟩
  have hs := short w ⟨hw.1,hw'.2.trans hi⟩ V ⟨hv.trans hv'.le,le_rfl⟩ he
  linarith [(abs_le.mp (abs_norm_sub_norm_le (E w) (F V))).1,prefix_bound w hw']

end SquarePeg.Exchange
