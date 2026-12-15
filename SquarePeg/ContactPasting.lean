import SquarePeg.RelativePhase
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Piecewise

/-!
# Contact pasting for a family of paths

A relative phase obstruction at the endpoint forces an absolute obstruction
on the contact relation. The hypothetical contact lift is extended as a
real function. Only its exponential is pasted to the exterior map.
-/

namespace SquarePeg.RelativePhase

open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] {Z : Set X} {F : X → Circle}

/-- The two closed sets in path space represent the exterior and the
closed interior. The values of G outside E are unrestricted. Even a lift
with no normalization on the contact set would give the contradiction. -/
theorem contact_pasting (hF : Essential Z F)
    {E D : Set (unitInterval × X)} (hE : IsClosed E) (hD : IsClosed D)
    (hcover : ∀ p, p ∈ E ∨ p ∈ D)
    (G : unitInterval × X → Circle) (hG : ContinuousOn G E)
    (hstart : ∀ x, (0,x) ∈ E ∧ G (0,x) = 1)
    (hend : ∀ x, (1,x) ∈ E ∧ G (1,x) = F x)
    (hfix : ∀ t, ∀ z ∈ Z, (t,z) ∈ E ∧ G (t,z) = 1) :
    Essential (∅ : Set ↥(E ∩ D)) (fun p => G p.val) := by
  classical
  rintro ⟨l, hl, he, _⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hE.inter hD)
    (⟨l, hl⟩ : C(↥(E ∩ D), ℝ))
  let P := E.piecewise G (fun p => Circle.exp (g p))
  have hP : Continuous P := by
    apply continuous_piecewise
    · intro p hp
      rw [frontier_eq_closure_inter_closure, hE.closure_eq] at hp
      have hs : Eᶜ ⊆ D := fun x hx => (hcover x).resolve_left hx
      let q : ↥(E ∩ D) := ⟨p, hp.1, closure_minimal hs hD hp.2⟩
      have hq : g p = l q := DFunLike.congr_fun hg q
      rw [hq]
      exact (he q).symm
    · rwa [hE.closure_eq]
    · exact (Circle.exp.continuous.comp g.continuous).continuousOn
  have hleft : ∀ x ∈ E, P x = G x := by
    intro x hx
    simp only [P, Set.piecewise, if_pos hx]
  have h0 : ∀ x, P (0,x) = 1 := fun x =>
    (hleft _ (hstart x).1).trans (hstart x).2
  have h1 : ∀ x, P (1,x) = F x := fun x =>
    (hleft _ (hend x).1).trans (hend x).2
  have hrel : ∀ t, ∀ z ∈ Z, P (t,z) = F z := by
    intro t z hz
    have h : ∀ s, P (s,z) = 1 :=
      fun s => (hleft _ (hfix s z hz).1).trans (hfix s z hz).2
    exact (h t).trans ((h 1).symm.trans (h1 z))
  have hconst : Essential Z (fun _ => (1 : Circle)) :=
    essential_homotopy hF P hP 1 0 h1 h0 hrel
  exact hconst ⟨fun _ => 0, continuous_const, fun _ => Circle.exp_zero, fun _ _ => rfl⟩

/-- An absolute obstruction survives projection to any space through
which the phase factors, including the image in physical chord space. -/
theorem essential_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → Circle} (hf : Essential ∅ f)
    (p : A → B) (hp : Continuous p) (g : B → Circle)
    (h : ∀ x, g (p x) = f x) :
    Essential (∅ : Set (Set.range p)) (fun y => g y.val) := by
  rintro ⟨l, hl, he, _⟩
  let q : A → Set.range p := fun x => ⟨p x, x, rfl⟩
  have hq : Continuous q := hp.subtype_mk _
  exact hf ⟨fun x => l (q x), hl.comp hq,
    fun x => (he (q x)).trans (h x), fun _ hx => hx.elim⟩


/-- Compact components admit arbitrarily small clopen neighborhoods. -/
theorem clopen_neighborhood {x : X} {U : Set X} (ho : IsOpen U)
    (hs : connectedComponent x ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  classical
  let P := fun S : Set X => ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ S ⊆ Vᶜ
  have h : P Uᶜ := by
    apply ho.isClosed_compl.isCompact.induction_on (p := P)
    · exact ⟨univ, isClopen_univ, mem_univ _, empty_subset _⟩
    · rintro s t hst ⟨V,hV,hx,ht⟩
      exact ⟨V,hV,hx,hst.trans ht⟩
    · rintro s t ⟨V,hV,hx,hvs⟩ ⟨W,hW,hy,hwt⟩
      refine ⟨V ∩ W,hV.inter hW,⟨hx,hy⟩,?_⟩
      rintro z (hz | hz) hzw
      · exact hvs hz hzw.1
      · exact hwt hz hzw.2
    · intro y hy
      have hn : y ∉ connectedComponent x := fun h => hy (hs h)
      rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at hn
      obtain ⟨V,hV⟩ := not_forall.mp hn
      exact ⟨V.valᶜ, mem_nhdsWithin_of_mem_nhds (V.property.1.1.isOpen_compl.mem_nhds hV),
        V.val, V.property.1, V.property.2, Subset.rfl⟩
  obtain ⟨V,hV,hx,hdis⟩ := h
  exact ⟨V,hV,hx,compl_subset_compl.mp hdis⟩

/-- One connected component already carries the absolute obstruction.
A componentwise lift extends to a clopen neighborhood by correcting
a Tietze extension with the principal argument. -/
theorem essential_component (hf : Essential ∅ F) (hc : Continuous F) :
    ∃ x : X, Essential (∅ : Set ↥(connectedComponent x))
      (fun y => F y.val) := by
  classical
  by_contra hn
  let P := fun S : Set X => ∃ V : Set X, IsClopen V ∧ S ⊆ V ∧
    ∃ f : X → ℝ, Continuous f ∧ ∀ y ∈ V, Circle.exp (f y) = F y
  have h : P univ := by
    apply isCompact_univ.induction_on (p := P)
    · exact ⟨∅,isClopen_empty,Subset.rfl,fun _ => 0,continuous_const,fun _ h => h.elim⟩
    · rintro s t hst ⟨V,hV,ht,hl⟩
      exact ⟨V,hV,hst.trans ht,hl⟩
    · rintro s t ⟨V,hV,hs,f,hf',he⟩ ⟨W,hW,ht,g,hg,hd⟩
      refine ⟨V ∪ W,hV.union hW,union_subset_union hs ht,V.piecewise f g,
        Continuous.piecewise ?_ hf' hg,?_⟩
      · simp [hV.frontier_eq]
      · intro y hy
        by_cases hmem : y ∈ V
        · simp only [Set.piecewise, if_pos hmem, he y hmem]
        · simp only [Set.piecewise, if_neg hmem, hd y (hy.resolve_left hmem)]
    · intro x _
      have hne : ¬ Essential (∅ : Set ↥(connectedComponent x))
          (fun y => F y.val) := fun h => hn ⟨x,h⟩
      unfold Essential at hne
      obtain ⟨l,hl,he,_⟩ := not_not.mp hne
      obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq
        (isClosed_connectedComponent (x := x)) (⟨l,hl⟩ : C(↥(connectedComponent x), ℝ))
      let q := fun y => F y / Circle.exp (g y)
      have hq : Continuous q := hc.div' (Circle.exp.continuous.comp g.continuous)
      have hq' : Continuous (fun y => (q y : ℂ)) := by
        have hval : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
        exact hval.comp hq
      let U := {y : X | (q y : ℂ) ∈ Complex.slitPlane}
      have hU : IsOpen U := Complex.isOpen_slitPlane.preimage hq'
      have hs : connectedComponent x ⊆ U := by
        intro y hy
        let z : ↥(connectedComponent x) := ⟨y,hy⟩
        have heq : g y = l z := DFunLike.congr_fun hg z
        have hz : Circle.exp (g y) = F y := heq ▸ he z
        change ((F y / Circle.exp (g y) : Circle) : ℂ) ∈ Complex.slitPlane
        rw [hz, div_self', Circle.coe_one]
        exact Complex.one_mem_slitPlane
      obtain ⟨V,hV,hx,hsub⟩ := clopen_neighborhood hU hs
      let f := fun y => Complex.arg (q y : ℂ) + g y
      have hfc : ContinuousOn f V := by
        refine ContinuousOn.add ?_ g.continuous.continuousOn
        intro y hy
        exact (ContinuousAt.comp' (f := fun t => (q t : ℂ)) (x := y)
          (Complex.continuousAt_arg (hsub hy)) hq'.continuousAt).continuousWithinAt
      refine ⟨V,mem_nhdsWithin_of_mem_nhds (hV.2.mem_nhds hx),
        V,hV,Subset.rfl,V.piecewise f (fun _ => 0),?_,?_⟩
      · apply continuous_piecewise
        · simp [hV.frontier_eq]
        · rwa [hV.1.closure_eq]
        · exact continuous_const.continuousOn
      · intro y hy
        simp only [Set.piecewise, if_pos hy, f, Circle.exp_add, Circle.exp_arg]
        exact div_mul_cancel _ _
  obtain ⟨V,_,hv,f,hf',he⟩ := h
  exact hf ⟨f,hf',fun x => he x (hv (mem_univ x)),fun _ hx => hx.elim⟩


/-- Physical form. E and D now live in the ambient space. The exterior
circle coordinate α is only required to be continuous on E. One compact
connected family of actual contacts carries a nonliftable chord phase. -/
theorem contact_chords {Y : Type*} [TopologicalSpace Y]
    {E D : Set Y} (hE : IsClosed E) (hD : IsClosed D)
    (hcover : ∀ p, p ∈ E ∨ p ∈ D)
    {α : Y → Circle} (hα : ContinuousOn α E)
    {P : unitInterval × X → Y} (hP : Continuous P)
    (hV : ∀ x, P (0,x) ∈ E ∩ D)
    (hQ : ∀ x, P (1,x) ∈ E)
    (hfix : ∀ t, ∀ z ∈ Z, P (t,z) = P (0,z))
    (hF : Essential Z (fun x => α (P (1,x)) / α (P (0,x)))) :
    ∃ C : Set (Y × Y), IsCompact C ∧ IsConnected C ∧
      (∀ c ∈ C, c.1 ∈ E ∩ D ∧ c.2 ∈ E ∩ D ∧
        ∃ (t : unitInterval) (x : X), c = (P (0,x), P (t,x))) ∧
      Essential (∅ : Set ↥C) (fun c => α c.val.2 / α c.val.1) := by
  let S := P ⁻¹' E
  let R := S ∩ P ⁻¹' D
  let G := fun p : unitInterval × X => α (P p) / α (P (0,p.2))
  have hG : ContinuousOn G S := by
    apply ContinuousOn.div'
    · exact hα.comp hP.continuousOn (fun _ h => h)
    · exact hα.comp (hP.comp (continuous_const.prodMk continuous_snd)).continuousOn
        (fun p _ => (hV p.2).1)
  have ho : Essential (∅ : Set ↥R) (fun p => G p.val) := by
    apply contact_pasting hF (hE.preimage hP) (hD.preimage hP)
      (fun p => hcover (P p)) G hG
    · exact fun x => ⟨(hV x).1, div_self' _⟩
    · exact fun x => ⟨hQ x, rfl⟩
    · intro t z hz
      exact ⟨show P (t,z) ∈ E by rw [hfix t z hz]; exact (hV z).1,
        show α (P (t,z)) / α (P (0,z)) = 1 by rw [hfix t z hz, div_self']⟩
  have hR : IsClosed R := (hE.preimage hP).inter (hD.preimage hP)
  letI : CompactSpace ↥R := isCompact_iff_compactSpace.mp hR.isCompact
  have hgr : Continuous (fun p : ↥R => G p.val) :=
    continuousOn_iff_continuous_restrict.mp (hG.mono inter_subset_left)
  obtain ⟨x,hx⟩ := essential_component ho hgr
  let A := connectedComponent x
  letI : CompactSpace ↥A := isCompact_iff_compactSpace.mp
    (isClosed_connectedComponent (x := x)).isCompact
  letI : ConnectedSpace ↥A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let b := fun p : ↥A => (P (0,p.val.val.2), P p.val.val)
  have hv : Continuous (fun p : ↥A => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hb : Continuous b :=
    (hP.comp (continuous_const.prodMk hv.snd)).prodMk (hP.comp hv)
  refine ⟨Set.range b, isCompact_range hb, isConnected_range hb, ?_,
    essential_image hx b hb (fun c => α c.2 / α c.1) (fun _ => rfl)⟩
  rintro _ ⟨p,rfl⟩
  exact ⟨hV _, p.val.property, p.val.val.1, p.val.val.2, rfl⟩

end SquarePeg.RelativePhase
