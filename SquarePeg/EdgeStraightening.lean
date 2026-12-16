import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

/-! # Straightening the large negative excursions on a parameter edge

Only the excursions reaching the larger threshold need replacement. Their
interiors cover a compact set even if the edge has infinitely many zeros.
-/

namespace SquarePeg.EdgeStraightening

open Set

/-- An entire negative component, including the zeros at both ends. -/
@[ext] structure Excursion (H : ℝ → ℝ) (a b : ℝ) where
  l : ℝ
  r : ℝ
  left : a ≤ l
  right : r ≤ b
  lt : l < r
  zl : H l = 0
  zr : H r = 0
  neg : ∀ x ∈ Ioo l r, H x < 0

variable {H : ℝ → ℝ} {a b : ℝ}

theorem excursion_at (hc : Continuous H) (ha : 0 ≤ H a) (hb : 0 ≤ H b)
    {x : ℝ} (hx : x ∈ Icc a b) (hn : H x < 0) :
    ∃ e : Excursion H a b, x ∈ Ioo e.l e.r := by
  have c := isClosed_eq hc (continuous_const (y := (0 : ℝ)))
  obtain ⟨p,hp,zp⟩ := intermediate_value_Icc' hx.1 hc.continuousOn
    (show (0 : ℝ) ∈ Icc (H x) (H a) from ⟨hn.le,ha⟩)
  obtain ⟨q,hq,zq⟩ := intermediate_value_Icc hx.2 hc.continuousOn
    (show (0 : ℝ) ∈ Icc (H x) (H b) from ⟨hn.le,hb⟩)
  obtain ⟨l,⟨hl,zl⟩,last⟩ := (isCompact_Icc.inter_right c).exists_isGreatest
    ⟨p,hp,zp⟩
  obtain ⟨r,⟨hr,zr⟩,first⟩ := (isCompact_Icc.inter_right c).exists_isLeast
    ⟨q,hq,zq⟩
  change H l = 0 at zl
  change H r = 0 at zr
  have lx := hl.2.lt_of_ne (by rintro rfl; exact hn.ne zl)
  have xr := hr.1.lt_of_ne (by rintro rfl; exact hn.ne zr)
  refine ⟨⟨l,r,hl.1,hr.2,lx.trans xr,zl,zr,?_⟩,lx,xr⟩
  intro y hy
  by_contra! h
  rcases le_total y x with hxy | hxy
  · obtain ⟨t,ht,zt⟩ := intermediate_value_Icc' hxy hc.continuousOn
      (show (0 : ℝ) ∈ Icc (H x) (H y) from ⟨hn.le,h⟩)
    exact not_le.mpr (hy.1.trans_le ht.1)
      (last (show t ∈ Icc a x ∩ {u | H u = 0} from
        ⟨⟨hl.1.trans (hy.1.le.trans ht.1),ht.2⟩,zt⟩))
  · obtain ⟨t,ht,zt⟩ := intermediate_value_Icc hxy hc.continuousOn
      (show (0 : ℝ) ∈ Icc (H x) (H y) from ⟨hn.le,h⟩)
    exact not_le.mpr (ht.2.trans_lt hy.2)
      (first (show t ∈ Icc x b ∩ {u | H u = 0} from
        ⟨⟨ht.1,ht.2.trans (hy.2.le.trans hr.2)⟩,zt⟩))

theorem disjoint_interiors {e f : Excursion H a b} (ne : e ≠ f) :
    Disjoint (Ioo e.l e.r) (Ioo f.l f.r) := by
  rw [Set.disjoint_left]
  intro x hx hy
  apply ne
  apply Excursion.ext
  · rcases lt_trichotomy e.l f.l with h | h | h
    · exact ((e.neg f.l ⟨h,hy.1.trans hx.2⟩).ne f.zl).elim
    · exact h
    · exact ((f.neg e.l ⟨h,hx.1.trans hy.2⟩).ne e.zl).elim
  · rcases lt_trichotomy e.r f.r with h | h | h
    · exact ((f.neg e.r ⟨hy.1.trans hx.2,h⟩).ne e.zr).elim
    · exact h
    · exact ((e.neg f.r ⟨hx.1.trans hy.2,h⟩).ne f.zr).elim

/-- The affine chord in the original time coordinate. -/
noncomputable def chord (X : ℝ → ℂ) (e : Excursion H a b) (x : ℝ) : ℂ :=
  let t := (x - e.l) / (e.r - e.l)
  (1 - t) • X e.l + t • X e.r

theorem chord_left (X : ℝ → ℂ) (e : Excursion H a b) : chord X e e.l = X e.l := by
  simp [chord]

theorem chord_right (X : ℝ → ℂ) (e : Excursion H a b) : chord X e e.r = X e.r := by
  simp [chord, (sub_pos.mpr e.lt).ne']

theorem chord_near (X : ℝ → ℂ) (e : Excursion H a b) {Y : ℂ} {h : ℝ}
    (hl : ‖X e.l - Y‖ < h) (hr : ‖X e.r - Y‖ < h)
    {x : ℝ} (hx : x ∈ Icc e.l e.r) : ‖chord X e x - Y‖ < h := by
  let t := (x - e.l) / (e.r - e.l)
  have pos := sub_pos.mpr e.lt
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) pos.le
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr
    ((div_le_one pos).mpr (sub_le_sub_right hx.2 _))
  have eq : chord X e x - Y = (1 - t) • (X e.l - Y) + t • (X e.r - Y) := by
    change (1 - t) • X e.l + t • X e.r - Y = _
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
  rw [eq]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hu, abs_of_nonneg ht]
  let m := max ‖X e.l - Y‖ ‖X e.r - Y‖
  calc
    _ ≤ (1 - t) * m + t * m := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
    _ = m := by rw [← add_mul, sub_add_cancel, one_mul]
    _ < h := max_lt hl hr

/-- Pasting all chords also works for any prescribed finite subfamily,
so one can replace excursions one at a time in a winding comparison. -/
theorem paste_chords (X : ℝ → ℂ) (hc : Continuous X) (s : Finset (Excursion H a b)) :
    ∃ W : ℝ → ℂ, Continuous W ∧
      (∀ x, (∀ e ∈ s, x ∉ Ioo e.l e.r) → W x = X x) ∧
      ∀ e ∈ s, ∀ x ∈ Icc e.l e.r, W x = chord X e x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X,hc,fun _ _ => rfl,by simp⟩
  | @insert e s he ih =>
    obtain ⟨W,hw,out,onInt⟩ := ih
    have z (x : ℝ) (hx : H x = 0) : W x = X x :=
      out x (fun f _ h => (f.neg x h).ne hx)
    let T := (Ioo e.l e.r).piecewise (chord X e) W
    have endeq (x : ℝ) (hx : x ∈ frontier (Ioo e.l e.r)) : chord X e x = W x := by
      rw [frontier_Ioo e.lt] at hx
      rcases hx with rfl | hx
      · exact (chord_left X e).trans (z _ e.zl).symm
      · rw [Set.mem_singleton_iff.mp hx]
        exact (chord_right X e).trans (z _ e.zr).symm
    have hch : Continuous (chord X e) := by unfold chord; fun_prop
    refine ⟨T, Continuous.piecewise endeq hch hw, ?_, ?_⟩
    · intro x h
      exact (piecewise_eq_of_notMem _ _ _ (h e (Finset.mem_insert_self _ _))).trans
        (out x (fun f hf => h f (Finset.mem_insert_of_mem hf)))
    · intro f hf x hx
      rcases Finset.mem_insert.mp hf with rfl | hf
      · by_cases h : x ∈ Ioo f.l f.r
        · exact piecewise_eq_of_mem _ _ _ h
        · rw [show T x = W x from piecewise_eq_of_notMem _ _ _ h]
          have front : x ∈ frontier (Ioo f.l f.r) := by
            rw [frontier, closure_Ioo f.lt.ne, isOpen_Ioo.interior_eq]
            exact ⟨hx,h⟩
          exact (endeq x front).symm
      · have outside : x ∉ Ioo e.l e.r := by
          intro h
          rcases hx.1.eq_or_lt with hleft | hleft
          · exact (e.neg x h).ne (hleft ▸ f.zl)
          rcases hx.2.eq_or_lt with hright | hright
          · exact (e.neg x h).ne (hright.symm ▸ f.zr)
          exact Set.disjoint_left.mp (disjoint_interiors (show e ≠ f by
            rintro rfl; exact he hf)) h ⟨hleft,hright⟩
        exact (piecewise_eq_of_notMem _ _ _ outside).trans (onInt f hf x hx)

/-- Straighten a finite family of entire negative excursions. Its open
intervals are disjoint, all zero parameters are fixed, and the replacement
is the exact affine chord on each closed interval. On negative samples it
stays within the larger threshold, including on all unselected excursions. -/
theorem straighten_edge (X : ℝ → ℂ) (Y : ℂ) (h : ℝ) (hh : 0 < h)
    (hc : Continuous X) (hcH : Continuous H) (ha : 0 ≤ H a) (hb : 0 ≤ H b)
    (short : ∀ x ∈ Icc a b, H x = 0 → ‖X x - Y‖ < h) :
    ∃ (s : Finset (Excursion H a b)) (W : ℝ → ℂ), Continuous W ∧
      (∀ e ∈ s, ∀ f ∈ s, e ≠ f → Disjoint (Ioo e.l e.r) (Ioo f.l f.r)) ∧
      (∀ x ∈ Icc a b, H x < 0 → 2*h ≤ ‖X x - Y‖ → ∃ e ∈ s, x ∈ Ioo e.l e.r) ∧
      (∀ x, (∀ e ∈ s, x ∉ Ioo e.l e.r) → W x = X x) ∧
      (∀ x, 0 ≤ H x → W x = X x) ∧
      (∀ e ∈ s, ∀ x ∈ Icc e.l e.r, W x = chord X e x ∧ ‖W x - Y‖ < h) ∧
      ∀ x ∈ Icc a b, H x < 0 → ‖W x - Y‖ < 2*h := by
  classical
  let K := Icc a b ∩ {x | H x ≤ 0} ∩ {x | 2*h ≤ ‖X x - Y‖}
  have compact : IsCompact K :=
    (isCompact_Icc.inter_right (isClosed_le hcH continuous_const)).inter_right
      (isClosed_le continuous_const (hc.sub continuous_const).norm)
  have cover : K ⊆ ⋃ e : Excursion H a b, Ioo e.l e.r := by
    rintro x ⟨⟨hx,hxH⟩,hfar⟩
    have hn : H x < 0 := lt_of_le_of_ne hxH (by
      intro heq
      exact not_le.mpr ((short x hx heq).trans (by linarith : h < 2*h)) hfar)
    exact mem_iUnion.mpr (excursion_at hcH ha hb hx hn)
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover
    (fun e : Excursion H a b => Ioo e.l e.r) (fun _ => isOpen_Ioo) cover
  have select (x : ℝ) (hx : x ∈ Icc a b) (hn : H x < 0) (hf : 2*h ≤ ‖X x - Y‖) :
      ∃ e ∈ s, x ∈ Ioo e.l e.r :=
    by
      obtain ⟨e,he,hm⟩ := mem_iUnion₂.mp (hs ⟨⟨hx,hn.le⟩,hf⟩)
      exact ⟨e,he,hm⟩
  obtain ⟨W,hw,out,inside⟩ := paste_chords X hc s
  have near (e : Excursion H a b) (he : e ∈ s) (x : ℝ) (hx : x ∈ Icc e.l e.r) :
      ‖W x - Y‖ < h := by
    rw [inside e he x hx]
    exact chord_near X e (short e.l ⟨e.left,e.lt.le.trans e.right⟩ e.zl)
      (short e.r ⟨e.left.trans e.lt.le,e.right⟩ e.zr) hx
  refine ⟨s,W,hw,fun _ _ _ _ ne => disjoint_interiors ne,select,out,
    fun x hx => out x (fun e _ hm => not_lt.mpr hx (e.neg x hm)),
    fun e he x hx => ⟨inside e he x hx,near e he x hx⟩,?_⟩
  intro x hx hn
  by_cases ht : ∃ e ∈ s, x ∈ Ioo e.l e.r
  · obtain ⟨e,he,hm⟩ := ht
    exact (near e he x (Ioo_subset_Icc_self hm)).trans (by linarith)
  · rw [out x (fun e he hm => ht ⟨e,he,hm⟩)]
    exact lt_of_not_ge (fun hfar => ht (select x hx hn hfar))

end SquarePeg.EdgeStraightening
