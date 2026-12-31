import SquarePeg.AngularIndex
import SquarePeg.IntegerFlux

/-! Integer multiplicities on the exact zero space: finite layer
independence, intrinsic weighted index, and its homotopy invariance. -/

noncomputable section
namespace SquarePeg.AngularIndex
open Set Filter Real Finset Grid DiagonalMeans
open scoped unitInterval Topology Classical

structure Multiplicity (F : Box → ℂ) where
  m : BaseZero F → ℤ
  cont : Continuous m
  clear : ∀ z, m z ≠ 0 → Inside z.val

namespace Multiplicity

variable {F : Box → ℂ} (M : Multiplicity F)

def layer (k : ℤ) : Selection F where
  roots := {z | M.m z = k ∧ k ≠ 0}
  clopen := by
    by_cases nk : k = 0
    · simpa [nk] using (isClopen_empty : IsClopen (∅ : Set (BaseZero F)))
    · have h := (isClopen_discrete ({k} : Set ℤ)).preimage M.cont
      simpa [nk] using h
  inside z h := M.clear z (fun e => h.2 (h.1.symm.trans e))

def IsSupport (s : Finset ℤ) : Prop :=
  0 ∉ s ∧ ∀ z : BaseZero F, M.m z ≠ 0 → M.m z ∈ s

theorem exists_support (cf : Continuous F) : ∃ s : Finset ℤ, M.IsSupport s := by
  haveI : CompactSpace (BaseZero F) :=
    isCompact_iff_compactSpace.mp (isClosed_eq cf continuous_const).isCompact
  have fin := (isCompact_range M.cont).finite inferInstance
  let s := fin.toFinset.erase 0
  exact ⟨s,Finset.notMem_erase _ _,fun z h =>
    Finset.mem_erase.mpr ⟨h,fin.mem_toFinset.mpr (mem_range_self z)⟩⟩

def support (cf : Continuous F) : Finset ℤ :=
  Classical.choose (M.exists_support cf)

theorem support_spec (cf : Continuous F) : M.IsSupport (M.support cf) :=
  Classical.choose_spec (M.exists_support cf)

def finiteIndex (cf : Continuous F) (s : Finset ℤ) : ℤ :=
  ∑ k ∈ s, k * AngularIndex.index cf (M.layer k)

private theorem term_zero_away (cf : Continuous F) {s : Finset ℤ}
    (hs : M.IsSupport s) {k : ℤ} (hk : k ∉ s) :
    k * AngularIndex.index cf (M.layer k) = 0 := by
  have e := index_no_selected cf (M.layer k) (fun z hz => by
    have m : M.m z = k := hz.1
    have non : M.m z ≠ 0 := fun h => hz.2 (m.symm.trans h)
    exact hk (m ▸ hs.2 z non))
  rw [e,mul_zero]

/-- Adding finitely many unused multiplicities changes no charge. -/
theorem finiteIndex_congr (cf : Continuous F) {s t : Finset ℤ}
    (hs : M.IsSupport s) (ht : M.IsSupport t) :
    M.finiteIndex cf s = M.finiteIndex cf t := by
  have a : M.finiteIndex cf s = M.finiteIndex cf (s ∪ t) := by
    unfold finiteIndex
    apply Finset.sum_subset (by intro k hk; exact Finset.mem_union_left t hk)
    intro k hk kn
    exact M.term_zero_away cf hs kn
  have b : M.finiteIndex cf t = M.finiteIndex cf (s ∪ t) := by
    unfold finiteIndex
    apply Finset.sum_subset (by intro k hk; exact Finset.mem_union_right s hk)
    intro k hk kn
    exact M.term_zero_away cf ht kn
  exact a.trans b.symm

def index (cf : Continuous F) : ℤ := M.finiteIndex cf (M.support cf)

/-- Any finite support and exact layer masks compute the intrinsic
weighted index. The support is not tied to a particular slice. -/
theorem index_read (cf : Continuous F) {s : Finset ℤ} (hs : M.IsSupport s)
    (h : ℤ → Box → ℝ) (ch : ∀ k, Continuous (h k))
    (sign : ∀ (k : ℤ) (z : BaseZero F), h k z.val = if M.m z = k then -1 else 1) :
    ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ s, (k:ℝ) * localFlux F (h k) n) = 2*π*(M.index cf:ℝ) := by
  have layers : ∀ᶠ n : ℕ in atTop, ∀ k ∈ s,
      localFlux F (h k) n = 2*π*(AngularIndex.index cf (M.layer k):ℝ) := by
    apply (eventually_all_finset _).mpr
    intro k hk
    have nk : k ≠ 0 := fun e => hs.1 (e ▸ hk)
    let B : Mask (M.layer k).roots :=
      ⟨h k,ch k,fun z => by simpa [layer,nk] using sign k z⟩
    exact index_holds cf (M.layer k) B
  have e : M.finiteIndex cf s = M.index cf :=
    M.finiteIndex_congr cf hs (M.support_spec cf)
  filter_upwards [layers] with n en
  rw [← e]
  unfold finiteIndex
  rw [Int.cast_sum,Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [en k hk,Int.cast_mul]
  ring

end Multiplicity

def movingSlice (G : Cube → ℂ) (t : I) (x : Box) : ℂ := G (t,x)

theorem continuous_movingSlice {G : Cube → ℂ} (cg : Continuous G) (t : I) :
    Continuous (movingSlice G t) :=
  cg.comp (continuous_const.prodMk continuous_id)

def liftZero {G : Cube → ℂ} (t : I) (z : BaseZero (movingSlice G t)) : MovingZero G :=
  ⟨(t,z.val),z.property⟩

theorem liftZero_cont {G : Cube → ℂ} (t : I) : Continuous (liftZero (G := G) t) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

structure MovingMultiplicity (G : Cube → ℂ) where
  m : MovingZero G → ℤ
  cont : Continuous m
  clear : ∀ z, m z ≠ 0 → Inside z.val.2

namespace MovingMultiplicity

variable {G : Cube → ℂ} (M : MovingMultiplicity G)

def slice (t : I) : Multiplicity (movingSlice G t) where
  m z := M.m (liftZero t z)
  cont := M.cont.comp (liftZero_cont t)
  clear z h := M.clear (liftZero t z) h

/-- The intrinsic weighted index conserves even though unselected
zeros may lie on the lateral faces. The integer label lives only
on the actual moving zero locus. -/
theorem index_transport (cg : Continuous G) :
    (M.slice 0).index (continuous_movingSlice cg 0) =
      (M.slice 1).index (continuous_movingSlice cg 1) := by
  obtain ⟨s,nz,all,h,ch,sign⟩ := exists_finite_masks cg M.cont
  have hs (t : I) : (M.slice t).IsSupport s :=
    ⟨nz,fun z hz => all (liftZero t z) hz⟩
  have reading (t : I) : ∀ᶠ n : ℕ in atTop,
      integerFaceFlux G s h n t =
        2*π*((M.slice t).index (continuous_movingSlice cg t):ℝ) := by
    exact (M.slice t).index_read (continuous_movingSlice cg t) (hs t)
      (fun k x => h k (t,x)) (fun k => (ch k).comp (continuous_const.prodMk continuous_id))
      (fun k z => sign k (liftZero t z))
  have preserve := integer_flux_transport cg s nz h ch sign M.clear
  obtain ⟨n,a,b,e⟩ := ((reading 0).and ((reading 1).and preserve)).exists
  have q : ((M.slice 0).index (continuous_movingSlice cg 0):ℝ) =
      ((M.slice 1).index (continuous_movingSlice cg 1):ℝ) :=
    mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) (a.symm.trans (e.trans b))
  exact Int.cast_injective q

end MovingMultiplicity

end SquarePeg.AngularIndex
end
