import SquarePeg.RootProjection
import SquarePeg.ComponentHits

/-!
# One component separating the two signs

A family of paths need not be compact. Connect any finite list in
path space, apply connected projection to their evaluations, then
pass to one component working for all paths.
-/

namespace SquarePeg.Exchange

open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

private theorem finite_paths {ι Y : Type*} [MetricSpace Y] (p : Y) (q : ι → Y)
    (P : Y → Prop) (hp : P p)
    (join : ∀ i, ∃ k : C(I, Y), k 0 = p ∧ k 1 = q i ∧ ∀ t, P (k t))
    (s : Finset ι) :
    ∃ K : Set Y, IsCompact K ∧ IsConnected K ∧ p ∈ K ∧
      (∀ i ∈ s, q i ∈ K) ∧ ∀ r ∈ K, P r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{p},isCompact_singleton,isConnected_singleton,rfl,by simp,by simpa⟩
  | @insert i s _ ih =>
    obtain ⟨K,hK,conn,mem,all,ok⟩ := ih
    obtain ⟨k,h0,h1,good⟩ := join i
    have ne : (K ∩ range k).Nonempty := ⟨p,mem,0,h0⟩
    refine ⟨K ∪ range k,hK.union (isCompact_range k.continuous),
      conn.union ne (isConnected_range k.continuous),.inl mem,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact .inr ⟨1,h1⟩
      · exact .inl (all _ h)
    · rintro r (hr | ⟨t,rfl⟩)
      · exact ok r hr
      · exact good t

variable [CompactSpace X]

omit [CompactSpace X] in
private theorem family_component {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [ConnectedSpace Y] (f : X → ℝ) (hf : Continuous f)
    (ev : Y × I → X) (he : Continuous ev)
    (h : ∀ y, f (ev (y,0)) ≤ 0 ∧ 0 ≤ f (ev (y,1))) :
    ∃ x : {z : X | f z = 0}, ∀ y : Y,
      ∃ z ∈ connectedComponent x, ∃ t : I, ev (y,t) = z.val := by
  obtain ⟨S,_,conn,hz,hit⟩ := root_projection (f ∘ ev) (hf.comp he)
    (fun k => (h k).1) (fun k => (h k).2)
  let v : ↥S → {x : X | f x = 0} := fun y => ⟨ev y.val,hz _ y.property⟩
  have hv : Continuous v := (he.comp continuous_subtype_val).subtype_mk _
  letI : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp conn
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥S)
  have sub := (isConnected_range hv).subset_connectedComponent (mem_range_self y)
  refine ⟨v y,fun i => ?_⟩
  obtain ⟨t,ht⟩ := hit i
  let z : ↥S := ⟨(i,t),ht⟩
  exact ⟨v z,sub (mem_range_self z),t,rfl⟩

/-- One compact connected subset of the zero locus meets every member
of a possibly noncompact family deformable to a common path with
opposite weak endpoint signs throughout the deformations. -/
theorem common_path_zero {ι Y : Type*} [MetricSpace Y] (f : X → ℝ) (hf : Continuous f)
    (eval : Y × I → X) (hEval : Continuous eval)
    (p : Y) (q : ι → Y) (hp : f (eval (p,0)) ≤ 0 ∧ 0 ≤ f (eval (p,1)))
    (join : ∀ i, ∃ k : C(I, Y), k 0 = p ∧ k 1 = q i ∧
      ∀ t, f (eval (k t,0)) ≤ 0 ∧ 0 ≤ f (eval (k t,1))) :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ (∀ x ∈ K, f x = 0) ∧
      ∀ i, ∃ t : I, eval (q i,t) ∈ K := by
  let Z := {x : X | f x = 0}
  letI : CompactSpace ↥Z := isCompact_iff_compactSpace.mp
    (isClosed_eq hf continuous_const).isCompact
  let F : ι → Set ↥Z := fun i => Subtype.val ⁻¹' range (fun t => eval (q i,t))
  have hF (i) : IsClosed (F i) :=
    (isCompact_range (hEval.comp (continuous_const (y := q i) |>.prodMk continuous_id))).isClosed.preimage continuous_subtype_val
  have h (s : Finset ι) : ∃ x : ↥Z, ∀ i ∈ s, (connectedComponent x ∩ F i).Nonempty := by
    obtain ⟨K,cK,hK,_,hs,hgood⟩ := finite_paths p q
      (fun r => f (eval (r,0)) ≤ 0 ∧ 0 ≤ f (eval (r,1))) hp join s
    letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp cK
    letI : ConnectedSpace ↥K := isConnected_iff_connectedSpace.mp hK
    let ev : ↥K × I → X := fun y => eval (y.1.val,y.2)
    have he : Continuous ev :=
      hEval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨x,hx⟩ := family_component f hf ev he (fun k => hgood _ k.property)
    refine ⟨x,fun i hi => ?_⟩
    obtain ⟨z,hz,t,ht⟩ := hx ⟨q i,hs i hi⟩
    exact ⟨z,hz,t,ht⟩
  obtain ⟨x,hx⟩ := component_hits F hF h
  refine ⟨Subtype.val '' connectedComponent x,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  · intro i
    obtain ⟨z,hz,t,ht⟩ := hx i
    exact ⟨t,z,hz,ht.symm⟩

end SquarePeg.Exchange
