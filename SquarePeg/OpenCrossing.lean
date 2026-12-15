import SquarePeg.StripCrossing
import SquarePeg.ComponentHits

/-! # A connected crossing without either boundary

Compact crossings of nested closed strips can be selected with a
common point. The component through that point in the open strip
then traverses its full range.
-/

namespace SquarePeg.Exchange
open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private def crosses (f : X → ℝ) (r : ℝ) (S : Set X) : Prop :=
  (∃ x ∈ S, f x = r) ∧ (∃ y ∈ S, f y = 1-r) ∧ ∀ x ∈ S, f x ∈ Icc r (1-r)

private def through (f : X → ℝ) (r : ℝ) : Set X :=
  {x | ∃ S : Set X, IsConnected S ∧ x ∈ S ∧ crosses f r S}

private theorem through_closed {f : X → ℝ} (hf : Continuous f) (r : ℝ) :
    IsClosed (through f r) := by
  let Z := f ⁻¹' Icc r (1-r)
  letI : CompactSpace ↥Z := isCompact_iff_compactSpace.mp (isClosed_Icc.preimage hf).isCompact
  let hits := fun a : ℝ => {x : ↥Z | (connectedComponent x ∩ {y | f y.val = a}).Nonempty}
  have closed (a) : IsClosed (hits a) :=
    component_meets_closed (isClosed_eq (hf.comp continuous_subtype_val) continuous_const)
  suffices through f r = Subtype.val '' (hits r ∩ hits (1-r)) by
    rw [this]
    exact ((closed _ |>.inter (closed _)).isCompact.image continuous_subtype_val).isClosed
  ext x
  constructor
  · rintro ⟨S,hs,hx,⟨p,hp,ep⟩,⟨q,hq,eq⟩,bound⟩
    let j : ↥S → ↥Z := fun y => ⟨y.val,bound _ y.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    letI : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp hs
    have h := (isConnected_range hj).subset_connectedComponent (mem_range_self (⟨x,hx⟩ : ↥S))
    exact ⟨j ⟨x,hx⟩,⟨⟨j ⟨p,hp⟩,h (mem_range_self _),ep⟩,
      ⟨j ⟨q,hq⟩,h (mem_range_self _),eq⟩⟩,rfl⟩
  · rintro ⟨y,⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩,rfl⟩
    refine ⟨Subtype.val '' connectedComponent y,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ⟨y,mem_connectedComponent,rfl⟩,⟨_,⟨p,hp,rfl⟩,ep⟩,⟨_,⟨q,hq,rfl⟩,eq⟩,?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact z.property

omit [CompactSpace X] in
private theorem through_finite {f : X → ℝ} (hf : Continuous f)
    (s : Finset (Ioo (0 : ℝ) (1/2))) :
    ∀ S : Set X, IsCompact S → IsConnected S →
      ∀ p ∈ S, ∀ q ∈ S, (∀ r ∈ s, f p ≤ r.val ∧ 1-r.val ≤ f q) →
      ∃ x ∈ S, ∀ r ∈ s, x ∈ through f r.val := by
  classical
  induction s using Finset.induction_on_min with
  | h0 => exact fun S _ _ p hp _ _ _ => ⟨p,hp,by simp⟩
  | step r s lt ih =>
    intro S hc hs p hp q hq span
    letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
    letI : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp hs
    have hr := span r (Finset.mem_insert_self _ _)
    obtain ⟨V,hv,cv,⟨a,ha,ea⟩,⟨b,hb,eb⟩,bd⟩ :=
      strip_crossing (f := fun x : ↥S => f x.val) (hf.comp continuous_subtype_val)
        (show r.val < 1-r.val by linarith [r.property.2]) ⟨p,hp⟩ ⟨q,hq⟩ hr.1 hr.2
    let W := Subtype.val '' V
    have cw : IsConnected W := cv.image _ continuous_subtype_val.continuousOn
    have hW : crosses f r.val W := by
      refine ⟨⟨a.val,⟨a,ha,rfl⟩,ea⟩,⟨b.val,⟨b,hb,rfl⟩,eb⟩,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact bd _ hy
    obtain ⟨x,hx,hit⟩ := ih W (hv.image continuous_subtype_val) cw
      a.val ⟨a,ha,rfl⟩ b.val ⟨b,hb,rfl⟩ (by
        intro u hu
        have hru : r.val ≤ u.val := (lt u hu).le
        rw [ea,eb]
        exact ⟨hru,sub_le_sub_left hru _⟩)
    refine ⟨x,?_,fun u hu => ?_⟩
    · obtain ⟨y,_,rfl⟩ := hx
      exact y.property
    · rcases Finset.mem_insert.mp hu with rfl | h
      · exact ⟨W,cw,hx,hW⟩
      · exact hit u h

/-- In a compact connected metric space, a continuous function taking
values at or beyond 0 and 1 traverses the full open interval on one
connected subset avoiding both endpoint levels. -/
theorem open_strip_crossing [ConnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (a b : X) (ha : f a ≤ 0) (hb : 1 ≤ f b) :
    ∃ S : Set X, IsConnected S ∧ f '' S = Ioo 0 1 := by
  let T := fun r : Ioo (0 : ℝ) (1/2) => through f r.val
  have fin (s : Finset (Ioo (0 : ℝ) (1/2))) : (univ ∩ ⋂ r ∈ s, T r).Nonempty := by
    obtain ⟨x,hx,h⟩ := through_finite hf s univ isCompact_univ isConnected_univ
      a (mem_univ _) b (mem_univ _) (fun r _ => ⟨ha.trans r.property.1.le,by linarith [r.property.1]⟩)
    exact ⟨x,hx,mem_iInter₂.mpr h⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty T (fun _ => through_closed hf _) fin
  let Z := f ⁻¹' Ioo 0 1
  have inside {r : ℝ} (hr : 0 < r) {S} (h : crosses f r S) : S ⊆ Z := by
    intro y hy
    exact ⟨hr.trans_le (h.2.2 y hy).1,lt_of_le_of_lt (h.2.2 y hy).2 (by linarith)⟩
  have xZ : x ∈ Z := by
    obtain ⟨S,_,hs,h⟩ := mem_iInter.mp hx ⟨1/4,by norm_num⟩
    exact inside (by norm_num) h hs
  let z : ↥Z := ⟨x,xZ⟩
  refine ⟨Subtype.val '' connectedComponent z,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨y,_,rfl⟩,rfl⟩
    exact y.property
  · intro t ht
    obtain ⟨r,hr,hm⟩ := exists_between (show 0 < min (min t (1-t)) (1/2) from
      lt_min (lt_min ht.1 (sub_pos.mpr ht.2)) (by norm_num))
    obtain ⟨S,hs,hxs,h⟩ := mem_iInter.mp hx ⟨r,hr,(lt_min_iff.mp hm).2⟩
    obtain ⟨p,hp,ep⟩ := h.1
    obtain ⟨q,hq,eq⟩ := h.2.1
    obtain ⟨u,hu,eu⟩ := hs.isPreconnected.intermediate_value hp hq hf.continuousOn
      (show t ∈ Icc (f p) (f q) by
        rw [ep,eq]
        obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp hm).1
        exact ⟨h₁.le,by linarith⟩)
    let j : ↥S → ↥Z := fun y => ⟨y.val,inside hr h y.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    letI : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp hs
    have sub : range j ⊆ connectedComponent z :=
      (isConnected_range hj).subset_connectedComponent ⟨⟨x,hxs⟩,rfl⟩
    exact ⟨u,⟨j ⟨u,hu⟩,sub (mem_range_self _),rfl⟩,eu⟩

end SquarePeg.Exchange
