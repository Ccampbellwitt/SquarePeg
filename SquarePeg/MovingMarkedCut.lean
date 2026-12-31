import SquarePeg.MarkedProduct
import SquarePeg.ObliqueCut

/-! Actual selected marker roots on the original moving complex zero
space give the integer multiplicity for an arbitrary oblique cut.
There is no scalar-cut graph assumption, and unselected roots may
meet endpoint or lateral walls. The endpoint multiplicity is exactly
the marked product in the corresponding fixed-gap slice. -/

noncomputable section
namespace SquarePeg.MovingMarkedCut
open Set Filter Real Grid DiagonalMeans AngularIndex LocalDegree
  TurningSectors DiagonalFibers
open scoped unitInterval Topology Classical

def restrictMarker (G : Cube → ℂ) (h : Cube × I → ℝ)
    (p : MovingZero G × I) : ℝ := h (p.1.val,p.2)

theorem restrictMarker_cont (G : Cube → ℂ) {h : Cube × I → ℝ}
    (ch : Continuous h) : Continuous (restrictMarker G h) :=
  ch.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

structure MarkedSelection (G : Cube → ℂ) (h : Cube × I → ℝ) where
  roots : Set (Zeros (restrictMarker G h))
  clopen : IsClopen roots
  ends : ∀ z ∈ roots, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1
  inside : ∀ z ∈ roots, Inside z.val.1.val.2

/-- The ambient marker at a fixed row, without changing its parameter
or its crossing sign. -/
def sliceMarker (h : Cube × I → ℝ) (t : I) (p : Box × I) : ℝ :=
  h ((t,p.1),p.2)

theorem sliceMarker_cont {h : Cube × I → ℝ} (ch : Continuous h) (t : I) :
    Continuous (sliceMarker h t) :=
  ch.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

def liftJoint {G : Cube → ℂ} {h : Cube × I → ℝ} (t : I)
    (z : Zeros (MarkedProduct.restrictMarker (movingSlice G t) (sliceMarker h t))) :
    Zeros (restrictMarker G h) :=
  ⟨(liftZero t z.val.1,z.val.2),z.property⟩

theorem liftJoint_cont {G : Cube → ℂ} {h : Cube × I → ℝ} (t : I) :
    Continuous (liftJoint (G := G) (h := h) t) :=
  (((liftZero_cont t).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

namespace MarkedSelection
variable {G : Cube → ℂ} {h : Cube × I → ℝ} (S : MarkedSelection G h)

def fiberMass (ch : Continuous h) (z : MovingZero G) : ℤ :=
  DiagonalFibers.mass (restrictMarker_cont G ch) z S.roots

theorem fiberMass_cont (ch : Continuous h) : Continuous (S.fiberMass ch) := by
  apply (TurningSectors.marked_degree (restrictMarker_cont G ch) S.clopen S.ends).congr
  intro z
  exact (DiagonalFibers.mass_eq (restrictMarker_cont G ch) z S.clopen).symm

theorem fiberMass_clear (ch : Continuous h) (z : MovingZero G)
    (nz : S.fiberMass ch z ≠ 0) : Inside z.val.2 := by
  by_contra no
  have empty : includeRoot (restrictMarker G h) z ⁻¹' S.roots = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    exact no (S.inside (includeRoot (restrictMarker G h) z t) ht)
  apply nz
  unfold fiberMass DiagonalFibers.mass
  rw [empty]
  exact Weight.empty _

def multiplicity (ch : Continuous h) : MovingMultiplicity G :=
  ⟨S.fiberMass ch,S.fiberMass_cont ch,S.fiberMass_clear ch⟩

/-- The SAME clopen selection of actual moving marked roots is
restricted to the endpoint row by the canonical inclusion. -/
def slice (t : I) : MarkedProduct.MarkedSelection (movingSlice G t) (sliceMarker h t) where
  roots := liftJoint t ⁻¹' S.roots
  clopen := S.clopen.preimage (liftJoint_cont t)
  ends z hz := S.ends (liftJoint t z) hz
  inside z hz := S.inside (liftJoint t z) hz

/-- Both sides use the identical scalar test on the identical
unit-interval root set, with the identical restricted zero selection. -/
theorem slice_mass (ch : Continuous h) (t : I)
    (z : BaseZero (movingSlice G t)) :
    S.fiberMass ch (liftZero t z) =
      (S.slice t).fiberMass (sliceMarker_cont ch t) z := by
  rfl

theorem slice_multiplicity (ch : Continuous h) (t : I) :
    (S.multiplicity ch).slice t = (S.slice t).multiplicity (sliceMarker_cont ch t) := by
  rfl

/-- Actual marked-product endpoint index equals stabilized oblique-cut
flux for the full original moving base, with signs of scalar folds
included. Separation from end faces is needed on nonzero actual
fiber mass, not on rejected zeros. -/
theorem marked_cut_index (cg : Continuous G) (ch : Continuous h) {g : Cube → ℝ}
    (cs : Continuous g)
    (low : ∀ z, S.fiberMass ch z≠0 → z.val.1=0 → g z.val<0)
    (high : ∀ z, S.fiberMass ch z≠0 → z.val.1=1 → 0<g z.val) :
    ∃ (s : Finset ℤ) (a : ℤ → Cube → ℝ),
      0∉s ∧ (∀ z, S.fiberMass ch z≠0 → S.fiberMass ch z∈s) ∧
      (∀ k, Continuous (a k)) ∧
      (∀ k (z : MovingZero G), a k z.val = if S.fiberMass ch z=k then -1 else 1) ∧
      ∀ᶠ n : ℕ in atTop, ObliqueCut.integerScalarCutFlux G g s a n =
        2*π*(((S.slice 0).multiplicity (sliceMarker_cont ch 0)).index
          (continuous_movingSlice cg 0):ℝ) := by
  let M := S.multiplicity ch
  obtain ⟨s,nz,all,a,ca,sign⟩ := exists_finite_masks cg M.cont
  refine ⟨s,a,nz,all,ca,sign,?_⟩
  rw [← S.slice_multiplicity ch 0]
  exact ObliqueCut.integer_cut_index cg cs M s nz all a ca sign low high

end MarkedSelection
end SquarePeg.MovingMarkedCut
end
