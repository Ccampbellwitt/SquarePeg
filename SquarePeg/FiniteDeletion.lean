import SquarePeg.ProbeCut

/-! Excluding small triangles on a connected set that meets one
fixed scale. The central core is unrestricted at smaller scales. -/
noncomputable section
namespace SquarePeg.FiniteDeletion
open Set StripEnds ProbePolygon ProbeEnd

variable {T : Type*} [TopologicalSpace T] {S : Set T} {b s h : T → ℝ}
  {l r η p : ℝ}

/-- Excision with an optional lower bound on the parameter gap.
Every test in the proof concerns the same member of the connection. -/
theorem exclude {a : ℝ} (n : IsPreconnected S)
    (cb : ContinuousOn b S) (cs : ContinuousOn s S) (ch : ContinuousOn h S)
    (start : ∃ x ∈ S, η ≤ s x)
    (cuts : ∀ x ∈ S, s x ≤ η → b x ≠ l ∧ b x ≠ r)
    (gap : ∀ x ∈ S, b x ∈ Icc l r → s x ≤ η → h x ≠ a)
    (wall : ∀ x ∈ S, b x ∈ Icc l r → s x = η → h x < a) :
    ∀ x ∈ S, b x ∈ Icc l r → a ≤ h x → η < s x := by
  classical
  let f := fun x => min (min (b x-l) (r-b x)) (min (η-s x) (h x-a))
  have cf : ContinuousOn f S := ((cb.sub continuousOn_const).inf
    (continuousOn_const.sub cb)).inf ((continuousOn_const.sub cs).inf (ch.sub continuousOn_const))
  have inner (x : T) (hx : x ∈ S) (hb : b x ∈ Icc l r) (hs : s x ≤ η)
      (ha : a ≤ h x) : 0 < f x := by
    have cut := cuts x hx hs
    have ne : s x ≠ η := fun e => (not_lt.mpr ha) (wall x hx hb e)
    exact lt_min (lt_min (sub_pos.mpr (lt_of_le_of_ne hb.1 cut.1.symm))
        (sub_pos.mpr (lt_of_le_of_ne hb.2 cut.2)))
      (lt_min (sub_pos.mpr (lt_of_le_of_ne hs ne))
        (sub_pos.mpr (lt_of_le_of_ne ha (gap x hx hb hs).symm)))
  intro x hx hb ha
  by_contra! hs
  obtain ⟨y,hy,hsy⟩ := start
  have first : f y ≤ 0 := (min_le_right _ _).trans
    ((min_le_left _ _).trans (sub_nonpos.mpr hsy))
  obtain ⟨z,hz,zero⟩ := n.intermediate_value hy hx cf
    (show 0 ∈ Icc (f y) (f x) from ⟨first,(inner _ hx hb hs ha).le⟩)
  have bounds : 0 ≤ f z := zero.ge
  simp only [f,le_min_iff,sub_nonneg] at bounds
  exact (inner _ hz bounds.1 bounds.2.1 bounds.2.2).ne' zero

/-- A small forbidden rectangle in the parameter and side plane. -/
theorem annulus (n : IsPreconnected S) (cb : ContinuousOn b S) (cs : ContinuousOn s S)
    (start : ∃ x ∈ S, η ≤ s x)
    (cuts : ∀ x ∈ S, s x ≤ η → b x ≠ l ∧ b x ≠ r)
    (wall : ∀ x ∈ S, b x ∈ Icc l r → s x ≠ η) :
    ∀ x ∈ S, b x ∈ Icc l r → η < s x := by
  have e := exclude (h := fun _ => 1) (a := 0) n cb cs continuousOn_const start cuts
    (fun _ _ _ _ => one_ne_zero) (fun x hx hb hs => (wall x hx hb hs).elim)
  exact fun x hx hb => e x hx hb zero_le_one

/-- The notch rules out the only possible exit at the threshold side.
Only at that side do we need the ordinary lower lift of the other mark. -/
theorem central {Z : Set Pt} {size : Pt → ℝ} {D : Cuts}
    (n : IsPreconnected Z) (sub : Z ⊆ region D) (cs : ContinuousOn size Z)
    (start : ∃ x ∈ Z, η ≤ size x)
    (cuts : ∀ x ∈ Z, size x ≤ η → x.1 ≠ l ∧ x.1 ≠ r)
    (ordinary : ∀ x ∈ Z, x.1 ∈ Icc l r → size x = η →
      D.α < x.1 ∧ x.1+x.2 < D.β) :
    ∀ x ∈ Z, x.1 ∈ Icc l r → η < size x := by
  apply annulus n continuous_fst.continuousOn cs start cuts
  intro x hx inside eq
  obtain ⟨ba,cb⟩ := ordinary x hx inside eq
  exact (sub hx).2.2.elim (not_le.mpr ba) (not_le.mpr cb)

/-- On the reverse family the small side exclusion in the core is
only on the upper half. The lower half can still approach the tip. -/
theorem upper {Z : Set Pt} {size : Pt → ℝ}
    (n : IsPreconnected Z) (cs : ContinuousOn size Z)
    (start : ∃ x ∈ Z, η ≤ size x)
    (cuts : ∀ x ∈ Z, size x ≤ η → x.1 ≠ l ∧ x.1 ≠ r)
    (localize : ∀ x ∈ Z, x.1 ∈ Icc l r → size x ≤ η → x.2 ≠ 1/2)
    (ordinary : ∀ x ∈ Z, x.1 ∈ Icc l r → size x = η → x.2 < 1/2) :
    ∀ x ∈ Z, x.1 ∈ Icc l r → 1/2 ≤ x.2 → η < size x :=
  exclude n continuous_fst.continuousOn cs continuous_snd.continuousOn
    start cuts localize ordinary

/-- Positive physical size away from the two vertical parameter cuts
extends to every interior point of their interval in the closure. -/
theorem at_limit {Z : Set Pt} {γ : ℝ → ℂ} {x : Pt} (c : Curve γ)
    (margin : ∀ y ∈ Z, y.1 ∈ Icc l r → η < size γ y)
    (hx : x ∈ closure Z) (b : x.1 ∈ Ioo l r) : η ≤ size γ x := by
  have ct : Continuous (size γ) := (c.cont.comp (continuous_fst.add continuous_snd) |>.sub
    (c.cont.comp continuous_fst)).norm
  have cl : IsClosed ({y : Pt | y.1 ∈ Ioo l r}ᶜ ∪ {y | η ≤ size γ y}) :=
    (isOpen_Ioo.preimage continuous_fst).isClosed_compl.union
      (isClosed_le continuous_const ct)
  exact (closure_minimal (fun y hy => or_iff_not_imp_left.mpr
    (fun h => (margin _ hy (Ioo_subset_Icc_self (not_not.mp h))).le)) cl hx).resolve_left
      (fun h => h b)

/-- For the probe this excludes both gap ends inside the outer cuts. -/
theorem ends {Z : Set Pt} {γ : ℝ → ℂ} {x : Pt} (c : Curve γ) (pe : 0 < η)
    (margin : ∀ y ∈ Z, y.1 ∈ Icc l r → η < size γ y)
    (hx : x ∈ closure Z) (gap : x.2 = 0 ∨ x.2 = 1) : x.1 ∉ Ioo l r := by
  intro b
  have q := pe.trans_le (at_limit c margin hx b)
  rcases gap with e|e <;> simp [size,e,c.period x.1] at q

/-- The reverse exclusion can be restricted to the high gap end. -/
theorem high_end {Z : Set Pt} {γ : ℝ → ℂ} {x : Pt} (c : Curve γ) (pe : 0 < η)
    (margin : ∀ y ∈ Z, y.1 ∈ Icc l r → 1/2 ≤ y.2 → η < size γ y)
    (hx : x ∈ closure Z) (gap : x.2 = 1) : x.1 ∉ Ioo l r := by
  have op : IsOpen {y : Pt | 1/2 < y.2} := isOpen_lt continuous_const continuous_snd
  have cm : x ∈ closure ({y : Pt | 1/2 < y.2} ∩ Z) :=
    op.inter_closure ⟨show x.2 > 1/2 by rw [gap]; norm_num, hx⟩
  exact ends c pe (fun _ hy hb => margin _ hy.2 hb hy.1.le) cm (Or.inr gap)

end SquarePeg.FiniteDeletion
end
