import SquarePeg.ClipPaths

/-!
# A level comparison inside two nested windows

The smaller window need contain only the first comparison. Both
comparisons lie in a convex filling. The paths testing a level may
leave this filling but stay in the larger window.
-/
noncomputable section
namespace SquarePeg.Run.Window
open Set Filter Topology LocalDegree

variable {r : Plane → ℝ} {j k : Plane → ℤ} {p q : Plane}
    (w : Window r j p q) (d v : Window r k p q)

def incl (s : w.D ⊆ v.D) (x : w.D) : v.D := ⟨x,s x.property⟩

theorem cont_incl (s : w.D ⊆ v.D) : Continuous (w.incl v s) :=
  continuous_subtype_val.subtype_mk _

theorem within {A : Set Plane} (a : A ⊆ w.D) (c : IsPreconnected A) :
    IsPreconnected ((Subtype.val : w.D → Plane) ⁻¹' A) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rwa [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr a]

def EqualOn (ξ : v.Z) (Q : Plane → ℝ) (E D : Set Plane) : Prop :=
  ∀ L ⊆ D, IsPreconnected L → (∀ z ∈ L, Q z = 0) →
    ∀ x y : v.D, x.val ∈ E → x.val ∈ L → y.val ∈ E → y.val ∈ L →
      Potential.EqualNear (f := v.residual) ξ x y

theorem simultaneous (s : d.D ⊆ v.D)
    {Q : Plane → ℝ} (cq : ContinuousOn Q d.D) {E : Set Plane} (c : IsCompact E)
    {ξ : v.Z} (off : ∀ z ∈ E, Q z = 0 → z ∉ v.part ξ) (same : v.EqualOn ξ Q E d.D) :
    ∃ V, IsClopen V ∧ ξ ∈ V ∧ ∀ P : Potential v.residual, P.Confined V →
      ∀ x : Zeros (Q ∘ (Subtype.val : d.D → Plane)), x.val.val ∈ E →
      ∀ y : Zeros (Q ∘ (Subtype.val : d.D → Plane)), y.val.val ∈ E →
        y ∈ connectedComponent x →
          P.value (d.incl v s x) = P.value (d.incl v s y) := by
  let X := Zeros (Q ∘ (Subtype.val : d.D → Plane))
  haveI : CompactSpace X := isCompact_iff_compactSpace.mp
    (isClosed_eq (continuousOn_iff_continuous_restrict.mp cq)
      (continuous_const (y := (0:ℝ)))).isCompact
  let f : X → Plane := fun z => z.val.val
  have cf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  apply Potential.uniform (S := f ⁻¹' E) (u := d.incl v s ∘ (Subtype.val : X → d.D))
    (c.isClosed.preimage cf).isCompact
  · exact fun x h => v.local_values ((d.cont_incl v s).comp continuous_subtype_val)
      (off (f x) h x.property)
  intro x hx y hy m
  apply same (f '' connectedComponent x) _ (isPreconnected_connectedComponent.image f cf.continuousOn)
    _ (d.incl v s x) (d.incl v s y) hx (mem_image_of_mem _ mem_connectedComponent) hy (mem_image_of_mem _ m)
  · rintro _ ⟨z,_,rfl⟩
    exact z.val.property
  rintro _ ⟨z,_,rfl⟩
  exact z.property


theorem compare_clip (a : w.D ⊆ d.D) (s : d.D ⊆ v.D)
    {ξ : v.Z} (hξ : ξ ∈ (w.send v (a.trans s)).support)
    {A B : Set Plane} (ac : IsCompact A) (aa : A ⊆ w.D) (ca : IsPreconnected A)
    (ap : p ∈ A) (aq : q ∈ A)
    (bc : IsCompact B) (bb : B ⊆ d.D) (cb : IsPreconnected B)
    (bp : p ∈ B) (bq : q ∈ B) (free : ∀ z ∈ B, r z < 0)
    {Q : Plane → ℝ} (cq : ContinuousOn Q d.D)
    (clip : ∀ z ∈ A, r z = 0 → j z = if Q z ≤ 0 then k z else 0)
    (off : ∀ z ∈ A, r z = 0 → Q z = 0 → k z = 0)
    (miss : ∀ z ∈ A ∪ B, Q z = 0 → z ∉ v.part ξ) :
    ¬ v.EqualOn ξ Q (A ∪ B) d.D := by
  intro same
  obtain ⟨V,o,m,t⟩ := d.simultaneous v s cq (ac.union bc) miss same
  obtain ⟨U,l,e,nz⟩ := hξ V o m
  let P := v.test.piece U l
  have cf : P.Confined V := by
    intro z hz
    exact (v.test.prescribed U l z).trans (indicator_of_notMem (mt (@e z) hz) _)
  let J := w.embed v (a.trans s)
  have cl : IsClopen (J ⁻¹' U) := l.preimage (w.embed_cont v (a.trans s))
  let T := w.test.piece _ cl
  let D := d.incl v s
  let R := P.pull D (d.cont_incl v s)
  have kill : ∀ z : d.Z, d.position z ∈ A ∪ B → Q (d.position z) = 0 → R.jump z = 0 := by
    intro z hz h
    rcases hz with i|i
    · rw [show R.jump z = P.jump (d.embed v s z) from rfl,v.test.prescribed]
      by_cases u : d.embed v s z ∈ U
      · exact (indicator_of_mem u _).trans (off _ i z.property h)
      exact indicator_of_notMem u _
    exact ((free _ i).ne z.property).elim
  have link (z : w.Z) (i : w.position z ∈ A) :
      T.jump z = if Q (w.position z) ≤ 0 then P.jump (J z) else 0 := by
    rw [w.test.prescribed,v.test.prescribed]
    by_cases h : J z ∈ U
    · rw [indicator_of_mem (show z ∈ J ⁻¹' U from h),indicator_of_mem h]
      exact clip _ i z.property
    rw [indicator_of_notMem (show z ∉ J ⁻¹' U from h),indicator_of_notMem h,ite_self]
  apply nz
  change w.test.count (J ⁻¹' U) = 0
  rw [w.test.evaluate cl T (w.test.prescribed _ cl)]
  exact R.cut_zero d.test.lifts d.test.cont (continuousOn_iff_continuous_restrict.mp cq)
    (w.cont_incl d a) (w.within aa ca) (a := w.test.p) (b := w.test.q) ap aq
    (d.within bb cb) bp bq
    (E := (Subtype.val : d.D → Plane) ⁻¹' (A ∪ B))
    (((ac.union bc).isClosed.preimage continuous_subtype_val).isCompact)
    (by rintro _ ⟨z,hz,rfl⟩; exact Or.inl hz) (fun _ i => Or.inr i)
    (fun z i => ((free _ i).ne z.property).elim) kill (t P cf) T link

end SquarePeg.Run.Window
