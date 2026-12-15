import SquarePeg.ContactPasting

/-! Connected matching of heights on the two arcs of a marked loop. -/

namespace SquarePeg.Exchange
open Set RelativePhase
open scoped Real unitInterval

private theorem square_lift (F : I × I → Circle) (hf : Continuous F)
    (h0 : F (0,0) = 1) :
    ∃ l : I × I → ℝ, Continuous l ∧ (∀ x, Circle.exp (l x) = F x) ∧ l (0,0) = 0 := by
  classical
  by_contra hn
  have he : Essential {(0,0)} F := by
    rintro ⟨l,hl,h,hz⟩
    exact hn ⟨l,hl,h,hz _ rfl⟩
  let H := fun p : I × (I × I) => F (p.1 * p.2.1, p.1 * p.2.2)
  have hc {X : Type} [TopologicalSpace X] {f g : X → I}
      (h : Continuous f) (k : Continuous g) : Continuous (fun x => f x * g x) :=
    ((continuous_subtype_val.comp h).mul (continuous_subtype_val.comp k)).subtype_mk _
  have hH : Continuous H := hf.comp
    ((hc (X := I × (I × I)) continuous_fst (continuous_fst.comp continuous_snd)).prodMk
      (hc (X := I × (I × I)) continuous_fst (continuous_snd.comp continuous_snd)))
  have he' : Essential {((0,0) : I × I)} (fun _ => (1 : Circle)) := by
    apply essential_homotopy he H hH 1 0
    · intro x
      simp [H]
    · intro x
      simp [H,h0]
    · rintro t z rfl
      simp [H]
  exact he' ⟨fun _ => 0, continuous_const, fun _ => Circle.exp_zero, fun _ _ => rfl⟩

private theorem edge_bound {D : Set (I × I)} (hd : IsConnected D)
    (h0 : (0,0) ∈ D) (h1 : (1,1) ∈ D)
    {v : I × I → ℝ} (hv : Continuous v) (hz : v (0,0) = 0)
    (he : ∀ x ∈ D, Circle.exp (v x) = 1) : v (1,1) < π := by
  by_contra! h
  obtain ⟨x,hx,eq⟩ := hd.isPreconnected.intermediate_value h0 h1 hv.continuousOn
    (show π ∈ Icc (v (0,0)) (v (1,1)) from ⟨hz ▸ Real.pi_pos.le,h⟩)
  exact Circle.exp_pi_ne_one (eq ▸ he x hx)

/-- Mountain climbers in continuum form. The endpoint extrema may be non-strict. -/
theorem equal_height (f g : I → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hF : ∀ t, f t ∈ Icc (f 0) (f 1)) (hG : ∀ t, g t ∈ Icc (g 0) (g 1)) :
    ∃ S : Set (I × I), IsCompact S ∧ IsConnected S ∧ (0,0) ∈ S ∧ (1,1) ∈ S ∧
      ∀ p ∈ S, f p.1 = g p.2 := by
  classical
  let Z := {p : I × I | f p.1 = g p.2}
  have hz : IsClosed Z := isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz.isCompact
  let a : Z := ⟨(0,0),h0⟩
  let b : Z := ⟨(1,1),h1⟩
  suffices hb : b ∈ connectedComponent a by
    refine ⟨Subtype.val '' connectedComponent a,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ⟨a,mem_connectedComponent,rfl⟩, ⟨b,hb,rfl⟩, ?_⟩
    rintro _ ⟨p,_,rfl⟩
    exact p.property
  by_contra hn
  obtain ⟨V,hV,ha,hsub⟩ := clopen_neighborhood (x := a)
    (isClosed_singleton (x := b)).isOpen_compl (by
      rintro x hx hxb
      exact hn ((show x = b from hxb) ▸ hx))
  have hb : b ∈ Vᶜ := fun h => hsub h rfl
  obtain ⟨u,hu,hv,_⟩ := exists_continuous_zero_one_of_isClosed
    (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
    (hV.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed (by
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      exact hy ((Subtype.ext he : y = x).symm ▸ hx))
  let w := fun p => π * u p
  have hw : Continuous w := continuous_const.mul u.continuous
  have w0 : w (0,0) = 0 := by
    have h : u (0,0) = 0 := hu ⟨a,ha,rfl⟩
    simp [w,h]
  have w1 : w (1,1) = π := by
    have h : u (1,1) = 1 := hv ⟨b,hb,rfl⟩
    simp [w,h]
  have agree (p : I × I) (hp : f p.1 = g p.2) :
      Circle.exp (w p) = Circle.exp (-w p) := by
    have h : Circle.exp (w p + w p) = 1 := by
      by_cases hx : (⟨p,hp⟩ : Z) ∈ V
      · have hh : u p = 0 := hu ⟨⟨p,hp⟩,hx,rfl⟩
        simp [w,hh]
      · have hh : u p = 1 := hv ⟨⟨p,hp⟩,hx,rfl⟩
        simpa [w,hh,two_mul] using Circle.exp_two_pi
    rw [← div_eq_one, ← Circle.exp_sub, sub_neg_eq_add]
    exact h
  let F := fun p : I × I => if f p.1 ≤ g p.2 then Circle.exp (w p) else Circle.exp (-w p)
  have hc : Continuous F := continuous_if_le (hf.comp continuous_fst) (hg.comp continuous_snd)
    (Circle.exp.continuous.comp hw).continuousOn (Circle.exp.continuous.comp hw.neg).continuousOn agree
  obtain ⟨l,hl,he,hl0⟩ := square_lift F hc (by simp [F,w0])
  let D := range (fun t : I => ((0 : I),t)) ∪ range (fun t : I => (t,(1 : I)))
  have hd : IsConnected D := IsConnected.union
    ⟨(0,1),⟨1,rfl⟩,⟨0,rfl⟩⟩ (isConnected_range (continuous_const.prodMk continuous_id))
      (isConnected_range (continuous_id.prodMk continuous_const))
  have hdle (p : I × I) (hp : p ∈ D) : f p.1 ≤ g p.2 := by
    rcases hp with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact h0.le.trans (hG t).1
    · exact (hF t).2.trans h1.le
  have hp := edge_bound hd (Or.inl ⟨0,rfl⟩) (Or.inr ⟨1,rfl⟩) (hw.sub hl)
    (by simp [w0,hl0]) (by
      intro p h
      rw [Circle.exp_sub, he, div_eq_one]
      exact (if_pos (hdle p h)).symm)
  let E := range (fun t : I => (t,(0 : I))) ∪ range (fun t : I => ((1 : I),t))
  have hd' : IsConnected E := IsConnected.union
    ⟨(1,0),⟨1,rfl⟩,⟨0,rfl⟩⟩ (isConnected_range (continuous_id.prodMk continuous_const))
      (isConnected_range (continuous_const.prodMk continuous_id))
  have hele (p : I × I) (h : p ∈ E) : g p.2 ≤ f p.1 := by
    rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact h0.ge.trans (hF t).1
    · exact (hG t).2.trans h1.ge
  have hn' := edge_bound hd' (Or.inl ⟨0,rfl⟩) (Or.inr ⟨1,rfl⟩) (hl.sub hw.neg)
    (by simp [w0,hl0]) (by
      intro p h
      rw [Circle.exp_sub, he, div_eq_one]
      unfold F
      split
      · exact agree p (le_antisymm (by assumption) (hele p h))
      · rfl)
  linarith

end SquarePeg.Exchange
