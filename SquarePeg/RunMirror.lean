import SquarePeg.RunBothScales

/-! Reverse the parameter while keeping the same unordered physical pair. -/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

def rev : Plane →ₗ[ℝ] Plane :=
  (-LinearMap.snd ℝ ℝ ℝ).prod (-LinearMap.fst ℝ ℝ ℝ)

@[simp] theorem rev_fst (z : Plane) : (rev z).1 = -z.2 := rfl
@[simp] theorem rev_snd (z : Plane) : (rev z).2 = -z.1 := rfl

@[simp] theorem rev_rev (z : Plane) : rev (rev z) = z := by ext <;> simp

theorem continuous_rev : Continuous rev :=
  continuous_snd.neg.prodMk continuous_fst.neg

theorem rev_pre (A : Set Plane) : rev ⁻¹' A = rev '' A := by
  ext x
  exact ⟨fun m => ⟨rev x,m,rev_rev _⟩,by rintro ⟨y,m,rfl⟩; simpa using m⟩

theorem rev_band (b : ℝ) : rev ⁻¹' SidePasting.band b = SidePasting.band b := by
  ext z
  simp only [SidePasting.band,mem_preimage,mem_setOf_eq,rev_snd,rev_fst,neg_sub_neg]

variable {r : Plane → ℝ} {j : Plane → ℤ} {p q : Plane} {T K : Set Plane}

namespace Window
variable (w : Window r j p q)

def mirror : Window (r ∘ rev) (j ∘ rev) (rev p) (rev q) where
  D := rev ⁻¹' w.D
  compact := by rw [rev_pre]; exact w.compact.image continuous_rev
  convex := w.convex.linear_preimage rev
  left := by simpa using w.left
  right := by simpa using w.right
  cont := w.cont.comp continuous_rev
  charge := w.charge.comp continuous_rev.continuousOn (fun _ h => h)

def project (z : w.mirror.Z) : w.Z :=
  ⟨⟨rev (w.mirror.position z),z.val.property⟩,z.property⟩

theorem project_cont : Continuous w.project :=
  ((continuous_rev.comp w.mirror.continuous_position).subtype_mk _).subtype_mk _

theorem mirror_receives (h : w.receives K) : w.mirror.receives (rev ⁻¹' K) := by
  obtain ⟨L,lk,x,hx,rfl⟩ := h
  let f : w.mirror.D → w.D := fun x => ⟨rev x,x.property⟩
  have cf : Continuous f := (continuous_rev.comp continuous_subtype_val).subtype_mk _
  have eq := w.mirror.test.compatible w.test f cf (fun _ => rfl)
    (Subtype.ext (rev_rev p)) (Subtype.ext (rev_rev q)) w.project w.project_cont
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨y,hy,m⟩ := w.mirror.test.weight.lift_component _ w.project_cont eq hx
  refine ⟨_,?_,y,hy,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  exact lk ⟨w.project t,(connectedComponent_eq m).symm.subset
    (w.project_cont.mapsTo_connectedComponent y ht),rfl⟩

end Window

theorem Captures.mirror (c : Captures r j p q T K) :
    Captures (r ∘ rev) (j ∘ rev) (rev p) (rev q) (rev ⁻¹' T) (rev ⁻¹' K) := by
  intro A a h
  obtain ⟨w,s,b,k⟩ := c (rev '' A) (image_subset_iff.mpr a) (h.image continuous_rev)
  refine ⟨w.mirror,preimage_mono s,?_,w.mirror_receives k⟩
  exact (image_subset_iff.mp b).trans (preimage_interior_subset_interior_preimage continuous_rev)

theorem Outside.mirror {a : ℝ} (e : Outside r T p a) :
    Outside (r ∘ rev) (rev ⁻¹' T) (rev p) (-a) := by
  obtain ⟨S,s,c,m,l,n⟩ := e
  refine ⟨rev '' S,?_,c.image _ continuous_rev.continuousOn,mem_image_of_mem _ m,
    image_closure_subset_closure_image continuous_rev (mem_image_of_mem _ l),?_⟩
  · rintro _ ⟨x,h,rfl⟩
    simpa using s h
  rintro _ ⟨x,h,rfl⟩
  simpa using n x h

end SquarePeg.Run
