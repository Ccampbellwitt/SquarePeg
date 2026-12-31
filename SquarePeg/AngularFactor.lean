import SquarePeg.AngularIndex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Multiplication by an arbitrary continuous nonzero complex factor
preserves the intrinsic selected-zero index. This handles chart
normalization factors, with no condition on unselected wall zeros. -/

noncomputable section
namespace SquarePeg.AngularIndex
open Set Filter Real Grid DiagonalMeans
open scoped unitInterval Topology Classical

def factorMap (F k : Box → ℂ) (x : Box) : ℂ := k x * F x

/-- The actual zero space does not change under a nowhere-zero factor. -/
theorem exists_factor_selection {F k : Box → ℂ} (S : Selection F)
    (nz : ∀ x, k x ≠ 0) :
    ∃ T : Selection (factorMap F k), ∀ x, T.selected x ↔ S.selected x := by
  let p : BaseZero (factorMap F k) → BaseZero F := fun z =>
    ⟨z.val,(mul_eq_zero.mp z.property).resolve_left (nz z.val)⟩
  have cp : Continuous p := continuous_subtype_val.subtype_mk _
  let T : Selection (factorMap F k) :=
    ⟨p ⁻¹' S.roots,S.clopen.preimage cp,fun z h => S.inside (p z) h⟩
  refine ⟨T,?_⟩
  intro x
  constructor
  · rintro ⟨e,m⟩
    exact ⟨(mul_eq_zero.mp e).resolve_left (nz x),m⟩
  · rintro ⟨e,m⟩
    exact ⟨by simp [factorMap,e],m⟩

/-- A nonzero factor sweep with endpoints 1 and k preserves local
charge. Every moving zero is an original zero, and the inherited
mask selects exactly the original clopen subset on every slice. -/
theorem index_factor_sweep {F k : Box → ℂ} (cf : Continuous F) (ck : Continuous k)
    (nz : ∀ x, k x ≠ 0)
    (S : Selection F) (T : Selection (factorMap F k))
    (same : ∀ x, T.selected x ↔ S.selected x)
    (K : Cube → ℂ) (cK : Continuous K) (nK : ∀ p, K p ≠ 0)
    (head : ∀ x, K (0,x)=1) (tail : ∀ x, K (1,x)=k x) :
    index cf S = index (ck.mul cf) T := by
  let B := S.chooseMask cf
  let G : Cube → ℂ := fun p => K p * F p.2
  let h : Cube → ℝ := fun p => B.h p.2
  have cg : Continuous G := cK.mul (cf.comp continuous_snd)
  have ch : Continuous h := B.cont.comp continuous_snd
  have fzero (p : Cube) (e : G p=0) : F p.2=0 :=
    (mul_eq_zero.mp e).resolve_left (nK p)
  have sep (p : Cube) (e : G p=0) : h p ≠ 0 := B.sep p.2 (fzero p e)
  have safe (p : Cube) (e : G p=0) (ng : h p<0) : Inside p.2 :=
    S.inside ⟨p.2,fzero p e⟩ ((B.negative ⟨p.2,fzero p e⟩).mp ng)
  have preserve := selected_masked_cube_flux cg ch safe sep
  have a := index_holds cf S B
  have neg (z : BaseZero (factorMap F k)) : B.h z.val<0 ↔ z ∈ T.roots := by
    constructor
    · intro ng
      have e : F z.val=0 := (mul_eq_zero.mp z.property).resolve_left (nz z.val)
      obtain ⟨_,m⟩ := (same z.val).mpr ((S.selected_iff B z.val).mpr ⟨e,ng⟩)
      exact m
    · intro m
      exact ((S.selected_iff B z.val).mp ((same z.val).mp ⟨z.property,m⟩)).2
  have b := index_holds_for (ck.mul cf) T B.cont
    (fun x e => B.sep x ((mul_eq_zero.mp e).resolve_left (nz x))) neg
  unfold HasValue at a b
  obtain ⟨n,an,bn,hn⟩ := (a.and (b.and preserve)).exists
  have h₀ : maskedFaceFlux G h n 0 = localFlux F B.h n := by
    rw [localFlux_eq]
    simp [maskedFaceFlux,faceCurl,G,h,head]
  have h₁ : maskedFaceFlux G h n 1 = localFlux (factorMap F k) B.h n := by
    rw [localFlux_eq]
    simp [maskedFaceFlux,faceCurl,G,h,tail,factorMap]
  have e := an.symm.trans (h₀.symm.trans (hn.1.trans (h₁.trans bn)))
  exact Int.cast_injective (mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) e)

private def unitMul (a b : I) : I :=
  ⟨(a:ℝ)*(b:ℝ),⟨mul_nonneg a.property.1 b.property.1,
    (mul_le_of_le_one_left b.property.1 a.property.2).trans b.property.2⟩⟩

/-- Coordinatewise contraction of the box to its lower left vertex. -/
def boxContract (p : Cube) : Box :=
  (unitMul p.1 p.2.1,unitMul p.1 p.2.2)

theorem boxContract_cont : Continuous boxContract := by
  have t : Continuous (fun p : Cube => (p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have a : Continuous (fun p : Cube => (p.2.1:ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have b : Continuous (fun p : Cube => (p.2.2:ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have c : Continuous (fun p : Cube => unitMul p.1 p.2.1) := (t.mul a).subtype_mk _
  have d : Continuous (fun p : Cube => unitMul p.1 p.2.2) := (t.mul b).subtype_mk _
  exact c.prodMk d

@[simp] theorem boxContract_zero (x : Box) : boxContract (0,x)=(0,0) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [boxContract,unitMul]

@[simp] theorem boxContract_one (x : Box) : boxContract (1,x)=x := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [boxContract,unitMul]

/-- A continuous nonzero factor has an explicit path from 1: contract
its argument in the domain to a point, and compensate the value at
the contraction center by one complex exponential. No continuous
logarithm of the whole factor is required. -/
def nonzeroFactorSweep (k : Box → ℂ) (p : Cube) : ℂ :=
  Complex.exp (((p.1:ℝ):ℂ)*Complex.log (k (0,0))) * k (boxContract p) / k (0,0)

theorem nonzeroFactorSweep_cont {k : Box → ℂ} (ck : Continuous k) :
    Continuous (nonzeroFactorSweep k) := by
  have t : Continuous (fun p : Cube => ((p.1:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  exact ((Complex.continuous_exp.comp (t.mul continuous_const)).mul
      (ck.comp boxContract_cont)).div_const _

theorem nonzeroFactorSweep_ne_zero {k : Box → ℂ} (nz : ∀ x, k x≠0) (p : Cube) :
    nonzeroFactorSweep k p ≠ 0 :=
  div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (nz _)) (nz _)

theorem nonzeroFactorSweep_zero {k : Box → ℂ} (nz : ∀ x, k x≠0) (x : Box) :
    nonzeroFactorSweep k (0,x)=1 := by
  have e : (((0:I):ℝ):ℂ)=0 := by change ((0:ℝ):ℂ)=0; norm_num
  rw [nonzeroFactorSweep,boxContract_zero,e,zero_mul,Complex.exp_zero,one_mul]
  exact div_self (nz _)

theorem nonzeroFactorSweep_one {k : Box → ℂ} (nz : ∀ x, k x≠0) (x : Box) :
    nonzeroFactorSweep k (1,x)=k x := by
  have e : (((1:I):ℝ):ℂ)=1 := by change ((1:ℝ):ℂ)=1; norm_num
  rw [nonzeroFactorSweep,boxContract_one,e,one_mul,Complex.exp_log (nz _)]
  field_simp [nz (0,0)] <;> ring

/-- A nonvanishing continuous complex normalization factor preserves
the index of every original clopen selection on a compact box. -/
theorem index_nonzero_factor {F k : Box → ℂ} (cf : Continuous F) (ck : Continuous k)
    (nz : ∀ x, k x≠0) (S : Selection F) :
    ∃ T : Selection (factorMap F k),
      (∀ x, T.selected x ↔ S.selected x) ∧ index cf S = index (ck.mul cf) T := by
  obtain ⟨T,same⟩ := exists_factor_selection S nz
  exact ⟨T,same,index_factor_sweep cf ck nz S T same (nonzeroFactorSweep k)
    (nonzeroFactorSweep_cont ck) (nonzeroFactorSweep_ne_zero nz)
    (nonzeroFactorSweep_zero nz) (nonzeroFactorSweep_one nz)⟩

end SquarePeg.AngularIndex
end
