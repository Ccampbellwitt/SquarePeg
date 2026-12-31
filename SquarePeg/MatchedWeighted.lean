import SquarePeg.MatchedChart
import SquarePeg.AngularWeighted

/-! Signed normalization of the actual integer-weighted zero locus.
The label at an individual base zero is transported, not chosen anew
from its local angular index. -/

noncomputable section
namespace SquarePeg.AngularIndex
open Set Real Finset Grid DiagonalMeans
open scoped unitInterval Topology Classical

/-- The zero-space homeomorphism induced by multiplication by a
nonzero function is the identity on ambient points. -/
def factorZero {F k : Box → ℂ} (nz : ∀ x, k x≠0) :
    BaseZero (factorMap F k) → BaseZero F :=
  fun z => ⟨z.val,(mul_eq_zero.mp z.property).resolve_left (nz z.val)⟩

theorem factorZero_cont {F k : Box → ℂ} (nz : ∀ x, k x≠0) :
    Continuous (factorZero (F := F) nz) :=
  continuous_subtype_val.subtype_mk _

def factorLift {F k : Box → ℂ} (z : BaseZero F) :
    BaseZero (factorMap F k) :=
  ⟨z.val,by simp [factorMap,z.property]⟩

@[simp] theorem factorZero_lift {F k : Box → ℂ} (nz : ∀ x, k x≠0)
    (z : BaseZero F) : factorZero nz (factorLift (k := k) z)=z :=
  Subtype.ext rfl

namespace Multiplicity
variable {F k : Box → ℂ} (M : Multiplicity F)

def factor (nz : ∀ x, k x≠0) : Multiplicity (factorMap F k) where
  m z := M.m (factorZero nz z)
  cont := M.cont.comp (factorZero_cont nz)
  clear z h := M.clear (factorZero nz z) h

theorem factor_support (nz : ∀ x, k x≠0) {s : Finset ℤ} (hs : M.IsSupport s) :
    (M.factor nz).IsSupport s :=
  ⟨hs.1,fun z h => hs.2 (factorZero nz z) h⟩

theorem factor_layer_selected (nz : ∀ x, k x≠0) (a : ℤ) (x : Box) :
    ((M.factor nz).layer a).selected x ↔ (M.layer a).selected x := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨(factorZero nz ⟨x,e⟩).property,h⟩
  · rintro ⟨e,h⟩
    refine ⟨(factorLift (k := k) ⟨x,e⟩).property,?_⟩
    exact h

theorem factor_finiteIndex (cf : Continuous F) (ck : Continuous k)
    (nz : ∀ x, k x≠0) (s : Finset ℤ) :
    M.finiteIndex cf s = (M.factor nz).finiteIndex (ck.mul cf) s := by
  unfold finiteIndex
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [index_factor_sweep cf ck nz (M.layer a) ((M.factor nz).layer a)
    (M.factor_layer_selected nz a) (nonzeroFactorSweep k)
    (nonzeroFactorSweep_cont ck) (nonzeroFactorSweep_ne_zero nz)
    (nonzeroFactorSweep_zero nz) (nonzeroFactorSweep_one nz)]

/-- Integer-weighted intrinsic index is invariant under the same
nowhere-zero complex normalization as the unit-weight index. -/
theorem factor_index (cf : Continuous F) (ck : Continuous k)
    (nz : ∀ x, k x≠0) :
    M.index cf = (M.factor nz).index (ck.mul cf) := by
  unfold index
  exact (M.factor_finiteIndex cf ck nz _).trans
    ((M.factor nz).finiteIndex_congr (ck.mul cf)
      (M.factor_support nz (M.support_spec cf)) ((M.factor nz).support_spec (ck.mul cf)))

end Multiplicity
end SquarePeg.AngularIndex

namespace SquarePeg.MatchedChart
open AngularIndex DiagonalMeans

theorem multiplicity_index_of_eq {F G : Box → ℂ} (e : F=G)
    (cf : Continuous F) (cg : Continuous G) (M : Multiplicity F) :
    ∃ N : Multiplicity G, M.index cf = N.index cg ∧
      ∀ z : BaseZero G, ∃ w : BaseZero F, w.val=z.val ∧ M.m w=N.m z := by
  subst G
  exact ⟨M,rfl,fun z => ⟨z,rfl,rfl⟩⟩

/-- The normalized matched-ends chart preserves all signed marker
multiplicities and their combined index in a common guarded box. -/
theorem matched_probe_weighted {X Y Z : Box → ℂ}
    (cx : Continuous X) (cy : Continuous Y) (cz : Continuous Z)
    (xz : ∀ p, X p≠Z p) (xy : ∀ p, X p≠Y p)
    (M : Multiplicity (fun p => ratio (X p) (Y p) (Z p)-target)) :
    ∃ (cf : Continuous (fun p => ratio (X p) (Y p) (Z p)-target))
      (cp : Continuous (fun p => LegOrder.probe (X p) (Y p) (Z p)))
      (N : Multiplicity (fun p => LegOrder.probe (X p) (Y p) (Z p))),
      M.index cf = N.index cp ∧
      ∀ (z : BaseZero (fun p => LegOrder.probe (X p) (Y p) (Z p))),
        ∃ w : BaseZero (fun p => ratio (X p) (Y p) (Z p)-target),
          w.val=z.val ∧ M.m w=N.m z := by
  let R (p : Box) := ratio (X p) (Y p) (Z p)
  let F (p : Box) := R p-target
  let K (p : Box) := normalFactor (R p)
  let P (p : Box) := LegOrder.probe (X p) (Y p) (Z p)
  have cR : Continuous R := (cy.sub cz).div (cx.sub cz) (fun p => sub_ne_zero.mpr (xz p))
  have cf : Continuous F := cR.sub continuous_const
  have ck : Continuous K := continuous_const.div (continuous_const.sub cR)
    (fun p => sub_ne_zero.mpr (Ne.symm (ratio_ne_one (xz p) (xy p))))
  have nz (p : Box) : K p≠0 := normalFactor_ne_zero (xz p) (xy p)
  have ep : factorMap F K=P := funext fun p => (probe_factor (xz p) (xy p)).symm
  have cFK : Continuous (factorMap F K) := ck.mul cf
  have cp : Continuous P := ep ▸ cFK
  obtain ⟨N,eq,labels⟩ := multiplicity_index_of_eq ep cFK cp (M.factor nz)
  exact ⟨cf,cp,N,(M.factor_index cf ck nz).trans eq,fun z => by
    obtain ⟨w,e,l⟩ := labels z
    exact ⟨factorZero nz w,e,l⟩⟩

end SquarePeg.MatchedChart
end
