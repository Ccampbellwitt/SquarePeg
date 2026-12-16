import SquarePeg.ArcSeparation
import SquarePeg.OpenCrossing

/-!
# One genuine sweep from arbitrary tests on marked configurations

The separator is allowed to depend on all coordinates, including the
marks. Only its signs at the two closed ends of the gap are prescribed.
The connected set obtained after discarding both ends still meets every
such test. This avoids using a collapsed configuration as a connector.
-/

namespace SquarePeg.Exchange
open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A continuous test separating the ends of a gap. -/
def EndTest (g f : X → ℝ) : Prop :=
  Continuous f ∧ (∀ x, g x = 0 → f x < 0) ∧ (∀ x, g x = 1 → 0 < f x)

private theorem spanning_component_of_tests (g : X → ℝ) (hg : Continuous g)
    (Z : Set X) (hz : IsClosed Z)
    (hit : ∀ f, EndTest g f → ∃ x ∈ Z, f x = 0) :
    ∃ a b : Z, g a = 0 ∧ g b = 1 ∧ b ∈ connectedComponent a := by
  letI : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hz.isCompact
  let L := {z : Z | g z = 0}
  let R := {z : Z | g z = 1}
  have hl : IsClosed L := isClosed_eq (hg.comp continuous_subtype_val) continuous_const
  have hr : IsClosed R := isClosed_eq (hg.comp continuous_subtype_val) continuous_const
  by_contra no
  obtain ⟨V,hv,sub,disj⟩ := (OuterArc.clopen_separation_iff hl hr).mpr
    (fun a ha => disjoint_left.mpr fun b hb hb' => no ⟨a,b,ha,hb',hb⟩)
  let A := {x | g x = 0} ∪ Subtype.val '' V
  let B := {x | g x = 1} ∪ Subtype.val '' Vᶜ
  have hA : IsClosed A := (isClosed_eq hg continuous_const).union
    (hv.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hB : IsClosed B := (isClosed_eq hg continuous_const).union
    (hv.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have sep : Disjoint A B := by
    apply disjoint_left.mpr
    rintro x (h | ⟨a,ha,rfl⟩) (k | ⟨b,hb,he⟩)
    · exact zero_ne_one ((show g x = 0 from h).symm.trans k)
    · subst x
      exact hb (sub h)
    · exact disjoint_left.mp disj ha k
    · exact hb ((Subtype.ext he : b = a).symm ▸ ha)
  obtain ⟨f,lo,hi,_⟩ := exists_continuous_zero_one_of_isClosed hA hB sep
  have neg (x) (hx : x ∈ A) : f x - 1 / 2 < 0 := by
    rw [show f x = 0 from lo hx]
    norm_num
  have pos (x) (hx : x ∈ B) : 0 < f x - 1 / 2 := by
    rw [show f x = 1 from hi hx]
    norm_num
  obtain ⟨x,hx,eq⟩ := hit (fun z => f z - 1/2)
    ⟨f.continuous.sub continuous_const,fun x h => neg x (.inl h),
      fun x h => pos x (.inl h)⟩
  by_cases h : (⟨x,hx⟩ : Z) ∈ V
  · exact (neg x (.inr ⟨⟨x,hx⟩,h,rfl⟩)).ne eq
  · exact (pos x (.inr ⟨⟨x,hx⟩,h,rfl⟩)).ne' eq

/-- If a closed marked solution set hits every separator, one connected
subset away from both end faces realizes every open gap and still hits
every separator. No regularity of the levels or path lifting is needed. -/
theorem open_sweep_of_tests (g : X → ℝ) (hg : Continuous g)
    (Z : Set X) (hz : IsClosed Z)
    (hit : ∀ f, EndTest g f → ∃ x ∈ Z, f x = 0) :
    ∃ S : Set X, S ⊆ Z ∧ IsConnected S ∧ g '' S = Ioo 0 1 ∧
      ∀ f, EndTest g f → ∃ x ∈ S, f x = 0 := by
  obtain ⟨a,b,ha,hb,mem⟩ := spanning_component_of_tests g hg Z hz hit
  letI : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hz.isCompact
  let K := connectedComponent a
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : ConnectedSpace ↥K := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let j : ↥K → X := fun x => x.val.val
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨W,hw,iw⟩ := open_strip_crossing (hg.comp hj) ⟨a,mem_connectedComponent⟩
    ⟨b,mem⟩ ha.le hb.ge
  let S := j '' W
  have hs : IsConnected S := hw.image _ hj.continuousOn
  have im : g '' S = Ioo 0 1 := by unfold S; rw [image_image]; exact iw
  refine ⟨S,?_,hs,im,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.val.property
  intro f hf
  have whole : g '' closure S = Icc 0 1 := by
    rw [← closure_Ioo zero_ne_one, ← im]
    exact Subset.antisymm (image_closure_subset_closure_image hg)
      (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image hg).isClosed)
  obtain ⟨p,hp,ep⟩ := (show (0 : ℝ) ∈ g '' closure S by rw [whole]; simp)
  obtain ⟨q,hq,eq⟩ := (show (1 : ℝ) ∈ g '' closure S by rw [whole]; simp)
  obtain ⟨x,⟨hx,hx'⟩⟩ := mem_closure_iff.mp hp _ (isOpen_lt hf.1 continuous_const)
    (hf.2.1 p ep)
  obtain ⟨y,⟨hy,hy'⟩⟩ := mem_closure_iff.mp hq _ (isOpen_lt continuous_const hf.1)
    (hf.2.2 q eq)
  exact hs.isPreconnected.intermediate_value hx' hy' hf.1.continuousOn
    (show (0 : ℝ) ∈ Icc (f x) (f y) from
      ⟨(show f x < 0 from hx).le,(show 0 < f y from hy).le⟩)

end SquarePeg.Exchange
