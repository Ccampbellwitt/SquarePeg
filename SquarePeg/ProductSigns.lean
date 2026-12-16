import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Fixed-coordinate tests on an open connected set of chords

Without a strict test along either coordinate, the two strict signs
force a whole open rectangle of zeros. No regularity of the zero set
is assumed.
-/

namespace SquarePeg.Exchange
open Set

/-- A single vertical test valid on a nonempty open interval of first
coordinates, or a horizontal test with the two roles exchanged.
The whole open box used by the test lies in the prescribed set. -/
def FixedAxisTest (U : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ c < d ∧ Ioo a b ×ˢ Ioo c d ⊆ U ∧
    ((∃ y ∈ Ioo c d, ∃ z ∈ Ioo c d, ∀ x ∈ Ioo a b, H (x,y) < 0 ∧ 0 < H (x,z)) ∨
     (∃ x ∈ Ioo a b, ∃ w ∈ Ioo a b, ∀ y ∈ Ioo c d, H (x,y) < 0 ∧ 0 < H (w,y)))

/-- A nonempty product of open intervals consisting entirely of zeros. -/
def ZeroRectangle (U : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ c < d ∧ Ioo a b ×ˢ Ioo c d ⊆ U ∧
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, H (x,y) = 0

private theorem open_box {U : Set (ℝ × ℝ)} (ho : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ U) :
    ∃ a b c d : ℝ, p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo c d ∧ Ioo a b ×ˢ Ioo c d ⊆ U := by
  obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hp)
  obtain ⟨a,b,hp₁,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨c,d,hp₂,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  exact ⟨a,b,c,d,hp₁,hp₂,(prod_mono h₁ h₂).trans sub⟩

private theorem mixed_box {U : Set (ℝ × ℝ)} {H : ℝ × ℝ → ℝ}
    (ho : IsOpen U) (hc : IsConnected U)
    (neg : ∃ p ∈ U, H p < 0) (pos : ∃ p ∈ U, 0 < H p)
    (hz : ¬ ZeroRectangle U H) :
    ∃ a b c d : ℝ, Ioo a b ×ˢ Ioo c d ⊆ U ∧
      (∃ p ∈ Ioo a b ×ˢ Ioo c d, H p < 0) ∧
      (∃ p ∈ Ioo a b ×ˢ Ioo c d, 0 < H p) := by
  let N := interior {p | H p ≤ 0}
  let P := interior {p | 0 ≤ H p}
  have nsub : N ⊆ {p | H p ≤ 0} := interior_subset
  have psub : P ⊆ {p | 0 ≤ H p} := interior_subset
  have gap : ¬ U ⊆ N ∪ P := by
    intro cover
    obtain ⟨x,hx,hneg⟩ := neg
    obtain ⟨y,hy,hpos⟩ := pos
    have xn : x ∈ N := by
      rcases cover hx with h | h
      · exact h
      · exact (not_le.mpr hneg (@psub x h)).elim
    have yp : y ∈ P := by
      rcases cover hy with h | h
      · exact (not_le.mpr hpos (@nsub y h)).elim
      · exact h
    obtain ⟨p,hp⟩ := hc.isPreconnected N P isOpen_interior isOpen_interior cover
      ⟨x,hx,xn⟩ ⟨y,hy,yp⟩
    have hop : IsOpen (U ∩ (N ∩ P)) :=
      ho.inter (isOpen_interior.inter isOpen_interior)
    obtain ⟨a,b,c,d,h₁,h₂,sub⟩ := open_box hop hp
    apply hz
    refine ⟨a,b,c,d,h₁.1.trans h₁.2,h₂.1.trans h₂.2,sub.trans inter_subset_left,?_⟩
    intro u hu v hv
    have both := (@sub (u,v) ⟨hu,hv⟩).2
    exact le_antisymm (@nsub (u,v) both.1) (@psub (u,v) both.2)
  obtain ⟨p,hp,hout⟩ := Set.not_subset.mp gap
  obtain ⟨a,b,c,d,h₁,h₂,sub⟩ := open_box ho hp
  have box : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  refine ⟨a,b,c,d,sub,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have inc : Ioo a b ×ˢ Ioo c d ⊆ {q | 0 ≤ H q} :=
      fun q hq => le_of_not_gt (fun h => hn ⟨q,hq,h⟩)
    exact hout (Or.inr (@interior_maximal _ _ _ _ inc box p ⟨h₁,h₂⟩))
  · apply Classical.byContradiction
    intro hn
    have inc : Ioo a b ×ˢ Ioo c d ⊆ {q | H q ≤ 0} :=
      fun q hq => le_of_not_gt (fun h => hn ⟨q,hq,h⟩)
    exact hout (Or.inl (@interior_maximal _ _ _ _ inc box p ⟨h₁,h₂⟩))

/-- Opposite strict signs force a robust test along one coordinate or
a nonempty open product of exact zeros. Continuity is local to U. -/
theorem product_signs {U : Set (ℝ × ℝ)} {H : ℝ × ℝ → ℝ}
    (ho : IsOpen U) (hc : IsConnected U) (hh : ContinuousOn H U)
    (neg : ∃ p ∈ U, H p < 0) (pos : ∃ p ∈ U, 0 < H p) :
    FixedAxisTest U H ∨ ZeroRectangle U H := by
  by_cases hz : ZeroRectangle U H
  · exact Or.inr hz
  left
  obtain ⟨a,b,c,d,sub,⟨p,hp,hn⟩,⟨q,hq,hg⟩⟩ := mixed_box ho hc neg pos hz
  let B := Ioo a b ×ˢ Ioo c d
  have box : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have co : ContinuousOn H B := hh.mono sub
  have nopen : IsOpen (B ∩ H ⁻¹' Iio 0) := co.isOpen_inter_preimage box isOpen_Iio
  have popen : IsOpen (B ∩ H ⁻¹' Ioi 0) := co.isOpen_inter_preimage box isOpen_Ioi
  let R := {x | (x,p.2) ∈ B ∩ H ⁻¹' Iio 0}
  let S := {y | (q.1,y) ∈ B ∩ H ⁻¹' Ioi 0}
  have ro : IsOpen R := nopen.preimage (continuous_id.prodMk continuous_const)
  have so : IsOpen S := popen.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨i,j,hi,rs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ro.mem_nhds (show p.1 ∈ R from ⟨hp,hn⟩))
  obtain ⟨k,l,hk,ss⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (so.mem_nhds (show q.2 ∈ S from ⟨hq,hg⟩))
  have cross : ∃ x ∈ Ioo i j, ∃ y ∈ Ioo k l, H (x,y) ≠ 0 := by
    by_contra! he
    apply hz
    refine ⟨i,j,k,l,hi.1.trans hi.2,hk.1.trans hk.2,?_,he⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact sub ⟨(rs hx).1.1,(ss hy).1.2⟩
  obtain ⟨x,hx,y,hy,hne⟩ := cross
  have xy : (x,y) ∈ B := ⟨(rs hx).1.1,(ss hy).1.2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have op : IsOpen {t | (x,t) ∈ B ∩ H ⁻¹' Iio 0} :=
      nopen.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨u,v,hm,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((op.inter so).mem_nhds (show y ∈ _ from ⟨⟨xy,h⟩,ss hy⟩))
    refine ⟨a,b,u,v,hp.1.1.trans hp.1.2,hm.1.trans hm.2,?_,
      Or.inr ⟨x,xy.1,q.1,hq.1,fun t ht => ⟨(hs ht).1.2,(hs ht).2.2⟩⟩⟩
    rintro ⟨w,t⟩ ⟨hw,ht⟩
    exact sub ⟨hw,(hs ht).2.1.2⟩
  · have op : IsOpen {t | (t,y) ∈ B ∩ H ⁻¹' Ioi 0} :=
      popen.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨u,v,hm,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((ro.inter op).mem_nhds (show x ∈ _ from ⟨rs hx,xy,h⟩))
    refine ⟨u,v,c,d,hm.1.trans hm.2,hq.2.1.trans hq.2.2,?_,
      Or.inl ⟨p.2,hp.2,y,xy.2,fun t ht => ⟨(hs ht).1.2,(hs ht).2.2⟩⟩⟩
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    exact sub ⟨(hs ht).1.1.1,hw⟩

end SquarePeg.Exchange
