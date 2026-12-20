import SquarePeg.ClipBuffer

/-!
# Carrying a supported full component through reversal

Mirror the two windows together. The local weight upstairs is
computed by pulling back the same full clopen in either order.
-/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

variable {r : Plane → ℝ} {j k : Plane → ℤ} {p q : Plane}
    {T G K : Set Plane}

theorem Window.mirror_send (w : Window r j p q) (v : Window r k p q)
    (s : w.D ⊆ v.D) (U : Set v.Z) (h : IsClopen U) :
    (w.send v s).val U =
      (w.mirror.send v.mirror (preimage_mono s)).val (v.project ⁻¹' U) := by
  let f : w.mirror.D → w.D := fun x => ⟨rev x,x.property⟩
  have cf : Continuous f := (continuous_rev.comp continuous_subtype_val).subtype_mk _
  exact w.mirror.test.compatible w.test f cf (fun _ => rfl)
    (Subtype.ext (rev_rev p)) (Subtype.ext (rev_rev q)) w.project w.project_cont
    (fun _ => rfl) (fun _ => rfl) _ (h.preimage (w.embed_cont v s))

theorem Sustains.mirror (h : Sustains r j k p q T G K) :
    Sustains (r ∘ rev) (j ∘ rev) (k ∘ rev) (rev p) (rev q)
      (rev ⁻¹' T) (rev ⁻¹' G) (rev ⁻¹' K) := by
  intro A a c
  obtain ⟨w,s,b,t⟩ := h (rev '' A) (image_subset_iff.mpr a) (c.image continuous_rev)
  refine ⟨w.mirror,preimage_mono s,(image_subset_iff.mp b).trans
    (preimage_interior_subset_interior_preimage continuous_rev),?_⟩
  intro B u d
  obtain ⟨v,l,m,f,x,sx,part⟩ := t (rev '' B) (image_subset_iff.mpr u) (d.image continuous_rev)
  obtain ⟨y,sy,e⟩ := (w.mirror.send v.mirror (preimage_mono f)).lift_component _
    v.project_cont (w.mirror_send v f) sx
  refine ⟨v.mirror,preimage_mono l,(image_subset_iff.mp m).trans
    (preimage_interior_subset_interior_preimage continuous_rev),preimage_mono f,y,sy,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact part ⟨v.project z,(connectedComponent_eq e).symm.subset
    (v.project_cont.mapsTo_connectedComponent y hz),rfl⟩

theorem Links.mirror (h : Links r T p q) : Links (r ∘ rev) (rev ⁻¹' T) (rev p) (rev q) := by
  obtain ⟨S,s,c,t,m,n,u⟩ := h
  refine ⟨rev '' S,?_,c.image continuous_rev,t.image _ continuous_rev.continuousOn,
    mem_image_of_mem _ m,mem_image_of_mem _ n,?_⟩
  · rintro _ ⟨x,h,rfl⟩
    simpa using s h
  rintro _ ⟨x,h,rfl⟩
  simpa using u x h

end SquarePeg.Run
