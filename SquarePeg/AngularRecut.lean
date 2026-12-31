import SquarePeg.AngularIndex

/-! Pullback through a continuous sweep of a planar chart, including
actual rectangular domain recuts. Only the selected zero set must
avoid all moving sides. No ordinary Brouwer degree is assumed. -/

noncomputable section
namespace SquarePeg.AngularIndex
open Set Filter Real Grid DiagonalMeans BoxWinding
open scoped unitInterval Topology Classical

/-- Pullback of the actual clopen selection along a chart. -/
theorem exists_pullback_selection {F : Box → ℂ} (S : Selection F)
    {φ : Box → Box} (cφ : Continuous φ)
    (clear : ∀ x, S.selected (φ x) → Inside x) :
    ∃ T : Selection (F ∘ φ), ∀ x, T.selected x ↔ S.selected (φ x) := by
  let p : BaseZero (F ∘ φ) → BaseZero F := fun z => ⟨φ z.val,z.property⟩
  have cp : Continuous p := (cφ.comp continuous_subtype_val).subtype_mk _
  let T : Selection (F ∘ φ) :=
    ⟨p ⁻¹' S.roots,S.clopen.preimage cp,fun z hz => clear z.val ⟨z.property,hz⟩⟩
  refine ⟨T,?_⟩
  intro x
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,h⟩
  · rintro ⟨e,h⟩
    exact ⟨e,h⟩

/-- Homotopic chart pullbacks have the same intrinsic localized index
provided the selected chart preimages never cross a lateral wall.
There is no requirement on rejected zeros on any wall. -/
theorem index_reparameterize {F : Box → ℂ} (cf : Continuous F)
    (S : Selection F) {φ : Box → Box} (cφ : Continuous φ)
    (T : Selection (F ∘ φ))
    (same : ∀ x, T.selected x ↔ S.selected (φ x))
    (H : Cube → Box) (cH : Continuous H)
    (head : ∀ x, H (0,x)=x) (tail : ∀ x, H (1,x)=φ x)
    (clear : ∀ p, S.selected (H p) → Inside p.2) :
    index cf S = index (cf.comp cφ) T := by
  let B := S.chooseMask cf
  let G : Cube → ℂ := F ∘ H
  let h : Cube → ℝ := B.h ∘ H
  have cg : Continuous G := cf.comp cH
  have ch : Continuous h := B.cont.comp cH
  have sep (p : Cube) (e : G p=0) : h p ≠ 0 := B.sep (H p) e
  have safe (p : Cube) (e : G p=0) (neg : h p<0) : Inside p.2 :=
    clear p ((S.selected_iff B (H p)).mpr ⟨e,neg⟩)
  have preserve := selected_masked_cube_flux cg ch safe sep
  have a := index_holds cf S B
  have neg (z : BaseZero (F ∘ φ)) : (B.h ∘ φ) z.val<0 ↔ z ∈ T.roots := by
    constructor
    · intro n
      obtain ⟨_,m⟩ := (same z.val).mpr
        ((S.selected_iff B (φ z.val)).mpr ⟨z.property,n⟩)
      exact m
    · intro m
      exact ((S.selected_iff B (φ z.val)).mp
        ((same z.val).mp ⟨z.property,m⟩)).2
  have b := index_holds_for (cf.comp cφ) T (B.cont.comp cφ)
    (fun x e => B.sep (φ x) e) neg
  unfold HasValue at a b
  obtain ⟨n,an,bn,hn⟩ := (a.and (b.and preserve)).exists
  have h0 : maskedFaceFlux G h n 0 = localFlux F B.h n := by
    rw [localFlux_eq]
    simp [maskedFaceFlux,faceCurl,G,h,head]
  have h1 : maskedFaceFlux G h n 1 = localFlux (F ∘ φ) (B.h ∘ φ) n := by
    rw [localFlux_eq]
    simp [maskedFaceFlux,faceCurl,G,h,tail]
  have e := an.symm.trans (h0.symm.trans (hn.1.trans (h1.trans bn)))
  exact Int.cast_injective (mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) e)

private theorem continuous_endpointSegment_dep {α : Type*} [TopologicalSpace α]
    {a b t : α → I} (ca : Continuous a) (cb : Continuous b) (ct : Continuous t) :
    Continuous (fun x => endpointSegment (a x) (b x) (t x)) := by
  have aa : Continuous (fun x => (a x:ℝ)) := continuous_subtype_val.comp ca
  have bb : Continuous (fun x => (b x:ℝ)) := continuous_subtype_val.comp cb
  have tt : Continuous (fun x => (t x:ℝ)) := continuous_subtype_val.comp ct
  have c : Continuous (fun x => (1-(t x:ℝ))*(a x:ℝ)+(t x:ℝ)*(b x:ℝ)) :=
    ((continuous_const.sub tt).mul aa).add (tt.mul bb)
  exact c.subtype_mk _

private theorem endpointSegment_unit (t : I) : endpointSegment 0 1 t=t := by
  apply Subtype.ext
  simp [endpointSegment]

def rectangleMap (l r b u : I) (x : Box) : Box :=
  (endpointSegment l r x.1,endpointSegment b u x.2)

theorem rectangleMap_cont (l r b u : I) : Continuous (rectangleMap l r b u) :=
  ((endpointSegment_cont l r).comp continuous_fst).prodMk
    ((endpointSegment_cont b u).comp continuous_snd)

/-- Starting with the whole unit box, move the two lower faces to l,b
and the two upper faces to r,u, linearly in the sweep parameter. -/
def rectangleSweep (l r b u : I) (p : Cube) : Box :=
  (endpointSegment (endpointSegment 0 l p.1) (endpointSegment 1 r p.1) p.2.1,
    endpointSegment (endpointSegment 0 b p.1) (endpointSegment 1 u p.1) p.2.2)

theorem rectangleSweep_cont (l r b u : I) : Continuous (rectangleSweep l r b u) :=
  (continuous_endpointSegment_dep
    ((endpointSegment_cont 0 l).comp continuous_fst)
    ((endpointSegment_cont 1 r).comp continuous_fst)
    (continuous_fst.comp continuous_snd)).prodMk
  (continuous_endpointSegment_dep
    ((endpointSegment_cont 0 b).comp continuous_fst)
    ((endpointSegment_cont 1 u).comp continuous_fst)
    (continuous_snd.comp continuous_snd))

theorem rectangleSweep_zero (l r b u : I) (x : Box) :
    rectangleSweep l r b u (0,x)=x := by
  simp [rectangleSweep,endpointSegment_unit]

theorem rectangleSweep_one (l r b u : I) (x : Box) :
    rectangleSweep l r b u (1,x)=rectangleMap l r b u x := by
  simp [rectangleSweep,rectangleMap]

private theorem segment_left_le (a t : I) :
    (endpointSegment 0 a t:ℝ) ≤ (a:ℝ) := by
  change (1-(t:ℝ))*0+(t:ℝ)*(a:ℝ) ≤ (a:ℝ)
  rw [mul_zero,zero_add]
  exact mul_le_of_le_one_left a.property.1 t.property.2

private theorem segment_right_ge (a t : I) :
    (a:ℝ) ≤ (endpointSegment 1 a t:ℝ) := by
  change (a:ℝ) ≤ (1-(t:ℝ))*1+(t:ℝ)*(a:ℝ)
  nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2)
    (sub_nonneg.mpr a.property.2)]

/-- If a selected target lies strictly between all four final
rectangle sides, every swept preimage lies inside the starting box. -/
theorem rectangleSweep_clear (l r b u : I) (p : Cube)
    (inside : (l:ℝ)<(rectangleSweep l r b u p).1 ∧
      ((rectangleSweep l r b u p).1:ℝ)<r ∧
      (b:ℝ)<(rectangleSweep l r b u p).2 ∧
      ((rectangleSweep l r b u p).2:ℝ)<u) : Inside p.2 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    have h : (l:ℝ)<(endpointSegment 0 l p.1:ℝ) := by
      simpa [rectangleSweep,e] using inside.1
    exact (not_lt_of_ge (segment_left_le l p.1)) h
  · intro e
    have h : (endpointSegment 1 r p.1:ℝ)<r := by
      simpa [rectangleSweep,e] using inside.2.1
    exact (not_lt_of_ge (segment_right_ge r p.1)) h
  · intro e
    have h : (b:ℝ)<(endpointSegment 0 b p.1:ℝ) := by
      simpa [rectangleSweep,e] using inside.2.2.1
    exact (not_lt_of_ge (segment_left_le b p.1)) h
  · intro e
    have h : (endpointSegment 1 u p.1:ℝ)<u := by
      simpa [rectangleSweep,e] using inside.2.2.2
    exact (not_lt_of_ge (segment_right_ge u p.1)) h

/-- Genuine rectangle localization, in its increasing coordinate
parametrization. No clear-boundary condition is imposed on roots
outside the selected clopen set. -/
theorem index_rectangle_recut {F : Box → ℂ} (cf : Continuous F)
    (S : Selection F) (l r b u : I)
    (inside : ∀ x, S.selected x →
      (l:ℝ)<x.1 ∧ (x.1:ℝ)<r ∧ (b:ℝ)<x.2 ∧ (x.2:ℝ)<u) :
    ∃ T : Selection (F ∘ rectangleMap l r b u),
      (∀ x, T.selected x ↔ S.selected (rectangleMap l r b u x)) ∧
      index cf S = index (cf.comp (rectangleMap_cont l r b u)) T := by
  have safe (p : Cube) (h : S.selected (rectangleSweep l r b u p)) :
      Inside p.2 := rectangleSweep_clear l r b u p (inside _ h)
  obtain ⟨T,same⟩ := exists_pullback_selection S (rectangleMap_cont l r b u)
    (fun x h => safe (1,x) (by simpa [rectangleSweep_one] using h))
  exact ⟨T,same,index_reparameterize cf S (rectangleMap_cont l r b u)
    T same (rectangleSweep l r b u) (rectangleSweep_cont l r b u)
    (rectangleSweep_zero l r b u) (rectangleSweep_one l r b u) safe⟩

end SquarePeg.AngularIndex
end
