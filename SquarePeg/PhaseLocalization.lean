import SquarePeg.ContactPasting

/-!
# Connected localization of relative phase obstructions

A lift off a closed exceptional set forces one connected component of
that set to meet every parameter slice. No path or finite fiber hypothesis
on the exceptional set or the configuration space is needed.
-/

namespace SquarePeg.RelativePhase

open Set

variable {X T : Type*} [MetricSpace X] [MetricSpace T] [CompactSpace X] [CompactSpace T]

private def Supports (Z : Set X) (a : T) (B : Set (T × X)) : Prop :=
  ∃ H : T × X → Circle, Continuous H ∧ Essential Z (fun x => H (a,x)) ∧
    ∃ f : T × X → ℝ, ContinuousOn f Bᶜ ∧ (∀ y ∉ B, Circle.exp (f y) = H y) ∧
      ∀ y : T × X, y.2 ∈ Z → y ∉ B ∧ f y = 0

variable {Z : Set X} {a : T} {A B : Set (T × X)}

/-- Extend the lift from a separating frontier and the fixed locus, then
paste its exponential on alternate sides. At least one piece retains the
obstruction, by addition of real lifts on the distinguished slice. -/
private theorem split_support (hz : IsClosed Z) (ha : IsClosed A) (hb : IsClosed B)
    (hd : Disjoint A B) (hs : Supports Z a (A ∪ B)) :
    Supports Z a A ∨ Supports Z a B := by
  classical
  obtain ⟨H,hH,he,f,hf,hfg,hz'⟩ := hs
  obtain ⟨U,ho,hi,hc⟩ := normal_exists_closure_subset ha hb.isOpen_compl
    (disjoint_left.mp hd)
  have hd' : closure Uᶜ ⊆ Aᶜ := by
    rw [ho.isClosed_compl.closure_eq]
    exact compl_subset_compl.mpr hi
  let R := frontier U ∪ (univ ×ˢ Z)
  have hr : IsClosed R := isClosed_frontier.union (isClosed_univ.prod hz)
  have hsub : R ⊆ (A ∪ B)ᶜ := by
    rintro y (h|h)
    · rw [frontier_eq_closure_inter_closure] at h
      exact fun e => e.elim (hd' h.2) (hc h.1)
    · exact (hz' y h.2).1
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hr
    (⟨R.restrict f, (hf.mono hsub).restrict⟩ : C(↥R, ℝ))
  have eq (y : T × X) (hy : y ∈ R) : g y = f y :=
    DFunLike.congr_fun hg ⟨y,hy⟩
  let G := fun y => Circle.exp (g y)
  have hg' : Continuous G := Circle.exp.continuous.comp g.continuous
  have agree : ∀ y ∈ frontier U, H y = G y := by
    intro y hy
    unfold G
    rw [eq y (Or.inl hy), hfg y (hsub (Or.inl hy))]
  let P := U.piecewise H G
  let Q := U.piecewise G H
  have hp : Continuous P := continuous_piecewise agree hH.continuousOn hg'.continuousOn
  have hq : Continuous Q := continuous_piecewise (fun y hy => (agree y hy).symm)
    hg'.continuousOn hH.continuousOn
  have gz (y : T × X) (hy : y.2 ∈ Z) : g y = 0 :=
    (eq y (Or.inr ⟨mem_univ _,hy⟩)).trans (hz' y hy).2
  by_cases h : Essential Z (fun x => P (a,x))
  · left
    refine ⟨P,hp,h,U.piecewise f g,?_,?_,?_⟩
    · apply ContinuousOn.piecewise (fun y hy => (eq y (Or.inl hy.2)).symm)
      · exact hf.mono (fun y hy e => e.elim hy.1 (hc hy.2))
      · exact g.continuous.continuousOn
    · intro y hy
      by_cases hu : y ∈ U
      · have hny : y ∉ A ∪ B := fun e => e.elim hy (hc (subset_closure hu))
        simp [P,Set.piecewise,hu,hfg y hny]
      · simp [P,Set.piecewise,hu,G]
    · intro y hy
      refine ⟨fun h => (hz' y hy).1 (Or.inl h),?_⟩
      simp [Set.piecewise,gz y hy,(hz' y hy).2]
  right
  have hq' : Essential Z (fun x => Q (a,x)) := by
    unfold Essential at h
    obtain ⟨l,hl,el,zl⟩ := not_not.mp h
    rintro ⟨m,hm,em,zm⟩
    refine he ⟨fun x => l x + m x - g (a,x),
      (hl.add hm).sub (g.continuous.comp (continuous_const.prodMk continuous_id)),?_,?_⟩
    · intro x
      rw [Circle.exp_sub,Circle.exp_add,el,em]
      by_cases hu : (a,x) ∈ U <;> simp [P,Q,G,Set.piecewise,hu]
    · intro x hx
      simp [zl x hx,zm x hx,gz (a,x) hx]
  refine ⟨Q,hq,hq',U.piecewise g f,?_,?_,?_⟩
  · apply ContinuousOn.piecewise (fun y hy => eq y (Or.inl hy.2))
    · exact g.continuous.continuousOn
    · exact hf.mono (fun y hy e => e.elim (hd' hy.2) hy.1)
  · intro y hy
    by_cases hu : y ∈ U
    · simp [Q,Set.piecewise,hu,G]
    · have hny : y ∉ A ∪ B := fun e => e.elim (fun ha => hu (hi ha)) hy
      simp [Q,Set.piecewise,hu,hfg y hny]
  · intro y hy
    refine ⟨fun h => (hz' y hy).1 (Or.inr h),?_⟩
    simp [Set.piecewise,gz y hy,(hz' y hy).2]

variable [ConnectedSpace T]

omit [CompactSpace T] in
private theorem meets_slice (hs : Supports Z a B) (t : T) :
    ∃ x : X, (t,x) ∈ B := by
  by_contra! h
  obtain ⟨H,hH,he,f,hf,hfg,hz⟩ := hs
  have e (s : T) (x : X) (hx : x ∈ Z) : H (s,x) = 1 := by
    rw [← hfg _ (hz (s,x) hx).1, (hz (s,x) hx).2, Circle.exp_zero]
  have h' : Essential Z (fun x => H (t,x)) := essential_homotopy he H hH a t
    (fun _ => rfl) (fun _ => rfl) (fun s x hx => (e s x hx).trans (e a x hx).symm)
  have hf' : Continuous (fun x => f (t,x)) := hf.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => h x)
  exact h' ⟨_,hf',fun x => hfg _ (h x),fun x hx => (hz (t,x) hx).2⟩

/-- A lift outside a closed set, normalized on the fixed locus, forces a
single connected component of that set to meet every parameter slice.
The conclusion applies even when there is no continuous choice of roots. -/
theorem spanning_component (hz : IsClosed Z) (hb : IsClosed B)
    {H : T × X → Circle} (hH : Continuous H) (he : Essential Z (fun x => H (a,x)))
    (f : T × X → ℝ) (hf : ContinuousOn f Bᶜ) (hfg : ∀ y ∉ B, Circle.exp (f y) = H y)
    (hfix : ∀ y : T × X, y.2 ∈ Z → y ∉ B ∧ f y = 0) :
    ∃ b : B, ∀ t : T, ∃ y ∈ connectedComponent b, y.val.1 = t := by
  classical
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp hb.isCompact
  let i : B → T × X := Subtype.val
  have hi : Continuous i := continuous_subtype_val
  have closed (W : Set ↥B) (hw : IsClopen W) : IsClosed (i '' W) :=
    (hw.1.isCompact.image hi).isClosed
  let P := fun S : Set ↥B => ∃ V : Set ↥B, IsClopen V ∧ S ⊆ V ∧
    ∀ W ⊆ V, IsClopen W → ¬ Supports Z a (i '' W)
  by_contra! hn
  have h : P univ := by
    apply isCompact_univ.induction_on (p := P)
    · refine ⟨∅,isClopen_empty,Subset.rfl,?_⟩
      intro W hw _ hs
      obtain ⟨_,y,hy,_⟩ := meets_slice hs a
      exact hw hy
    · rintro s t hst ⟨V,hv,ht,hh⟩
      exact ⟨V,hv,hst.trans ht,hh⟩
    · rintro s t ⟨V,hv,hs,hv'⟩ ⟨W,hw,ht,hw'⟩
      refine ⟨V ∪ W,hv.union hw,union_subset_union hs ht,?_⟩
      intro L hl hc hsup
      have dis : Disjoint (i '' (L ∩ V)) (i '' (L \ V)) := by
        rw [disjoint_left]
        rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
        have hy' : y = x := Subtype.ext hyx
        exact hy.2 (hy'.symm ▸ hx.2)
      have eq : i '' L = i '' (L ∩ V) ∪ i '' (L \ V) := by
        rw [← image_union, inter_union_diff]
      rw [eq] at hsup
      rcases split_support hz (closed _ (hc.inter hv)) (closed _ (hc.diff hv)) dis hsup with h|h
      · exact hv' _ inter_subset_right (hc.inter hv) h
      · exact hw' _ (fun _ hy => (hl hy.1).resolve_left hy.2) (hc.diff hv) h
    · intro b _
      obtain ⟨t, ht⟩ := hn b
      let U := {y : B | y.val.1 ≠ t}
      have ho : IsOpen U := (isClosed_eq hi.fst (continuous_const (y := t))).isOpen_compl
      obtain ⟨V,hv,hb',hs⟩ := clopen_neighborhood (x := b) ho (fun _ h => ht _ h)
      refine ⟨V,mem_nhdsWithin_of_mem_nhds (hv.2.mem_nhds hb'),V,hv,Subset.rfl,?_⟩
      intro W hw _ hs'
      obtain ⟨x,y,hy,heq⟩ := meets_slice hs' t
      exact hs (hw hy) (congrArg Prod.fst heq)
  obtain ⟨V,hv,hs,hh⟩ := h
  have eq : i '' V = B := by
    ext y
    constructor
    · rintro ⟨z,_,rfl⟩
      exact z.property
    · exact fun h => ⟨⟨y,h⟩,hs (mem_univ _),rfl⟩
  apply hh V Subset.rfl hv
  rw [eq]
  exact ⟨H,hH,he,f,hf,hfg,hfix⟩

/-- A connected family at an exact prescribed angle, obtained by cutting
the circle at this angle on the complement of its level. -/
theorem spanning_level (hz : IsClosed Z) {H : T × X → Circle} (hH : Continuous H)
    (he : Essential Z (fun x => H (a,x))) (hfix : ∀ y : T × X, y.2 ∈ Z → H y = 1)
    (u : Circle) (hu : u ≠ 1) :
    ∃ C : Set (T × X), IsCompact C ∧ IsConnected C ∧
      (∀ y ∈ C, H y = u) ∧ ∀ t : T, ∃ x : X, (t,x) ∈ C := by
  let B := {y | H y = u}
  have hb : IsClosed B := isClosed_eq hH continuous_const
  obtain ⟨f,hf,hg,hz'⟩ := lift_off (Z := univ ×ˢ Z) hH (fun y hy => hfix y hy.2) u hu
  obtain ⟨b, hs⟩ := spanning_component hz hb hH he f hf hg (fun y hy => hz' y ⟨mem_univ _,hy⟩)
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp hb.isCompact
  refine ⟨Subtype.val '' connectedComponent b,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · intro t
    obtain ⟨y,hy,rfl⟩ := hs t
    exact ⟨y.val.2,y,hy,rfl⟩

end SquarePeg.RelativePhase
