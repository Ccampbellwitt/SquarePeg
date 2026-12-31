import SquarePeg.AngularMask
import SquarePeg.GridRefinement

/-! The intrinsic integer index of a clopen selection of the actual
planar zero locus. Independence of mask and local residual germs,
normalization and additivity use exact angular-grid equalities. -/

noncomputable section
namespace SquarePeg.AngularIndex
open Set Filter Real Grid DiagonalMeans BoxWinding
open scoped unitInterval Topology Classical

abbrev BaseZero (F : Box → ℂ) := {x : Box // F x = 0}

structure Selection (F : Box → ℂ) where
  roots : Set (BaseZero F)
  clopen : IsClopen roots
  inside : ∀ z ∈ roots, Inside z.val

namespace Selection

def empty (F : Box → ℂ) : Selection F :=
  ⟨∅,isClopen_empty,by simp⟩

def all {F : Box → ℂ} (clear : ∀ z : BaseZero F, Inside z.val) : Selection F :=
  ⟨univ,isClopen_univ,fun z _ => clear z⟩

def union {F : Box → ℂ} (S T : Selection F) : Selection F :=
  ⟨S.roots ∪ T.roots,S.clopen.union T.clopen,
    fun z h => h.elim (S.inside z) (T.inside z)⟩

def selected {F : Box → ℂ} (S : Selection F) (x : Box) : Prop :=
  ∃ e : F x = 0, (⟨x,e⟩ : BaseZero F) ∈ S.roots

end Selection

structure Mask {F : Box → ℂ} (U : Set (BaseZero F)) where
  h : Box → ℝ
  cont : Continuous h
  sign : ∀ z : BaseZero F, h z.val = if z ∈ U then -1 else 1

namespace Mask

variable {F : Box → ℂ} {U : Set (BaseZero F)} (B : Mask U)

theorem negative (z : BaseZero F) : B.h z.val < 0 ↔ z ∈ U := by
  by_cases hz : z ∈ U
  · rw [B.sign,if_pos hz]
    simp [hz]
  · rw [B.sign,if_neg hz]
    simp [hz]

theorem separated (z : BaseZero F) : B.h z.val ≠ 0 := by
  rw [B.sign]
  split <;> norm_num

theorem sep (x : Box) (e : F x = 0) : B.h x ≠ 0 :=
  B.separated ⟨x,e⟩

end Mask

theorem exists_mask {F : Box → ℂ} (cf : Continuous F)
    {U : Set (BaseZero F)} (cl : IsClopen U) : Nonempty (Mask U) := by
  haveI : CompactSpace (BaseZero F) :=
    isCompact_iff_compactSpace.mp (isClosed_eq cf continuous_const).isCompact
  let p : BaseZero F → Box := Subtype.val
  have cp : Continuous p := continuous_subtype_val
  have inj : Function.Injective p := fun _ _ h => Subtype.ext h
  have s : Disjoint (p '' U) (p '' Uᶜ) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy ((inj e).symm ▸ hx)
  obtain ⟨u,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed
    (cl.isClosed.isCompact.image cp).isClosed
    (cl.compl.isClosed.isCompact.image cp).isClosed s
  refine ⟨⟨fun x => 2 * u x - 1,
    (continuous_const.mul u.continuous).sub continuous_const,?_⟩⟩
  intro z
  change 2 * u (p z) - 1 = _
  by_cases hz : z ∈ U
  · rw [if_pos hz,zero (mem_image_of_mem p hz)]
    norm_num
  rw [if_neg hz,one (mem_image_of_mem p (show z ∈ Uᶜ from hz))]
  norm_num

namespace Selection

variable {F : Box → ℂ} (S : Selection F)

theorem selected_iff (B : Mask S.roots) (x : Box) :
    S.selected x ↔ F x = 0 ∧ B.h x < 0 := by
  constructor
  · rintro ⟨e,z⟩
    exact ⟨e,(B.negative ⟨x,e⟩).mpr z⟩
  · rintro ⟨e,z⟩
    exact ⟨e,(B.negative ⟨x,e⟩).mp z⟩

def chooseMask (cf : Continuous F) : Mask S.roots :=
  Classical.choice (exists_mask cf S.clopen)

end Selection

def HasValue (F : Box → ℂ) (h : Box → ℝ) (q : ℤ) : Prop :=
  ∀ᶠ n : ℕ in atTop, localFlux F h n = 2 * π * (q : ℝ)

theorem value_unique {F : Box → ℂ} {h : Box → ℝ} {q r : ℤ}
    (a : HasValue F h q) (b : HasValue F h r) : q = r := by
  obtain ⟨_,ha,hb⟩ := (Filter.Eventually.and a b).exists
  have e : (q:ℝ) = (r:ℝ) :=
    mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) (ha.symm.trans hb)
  exact Int.cast_injective e

theorem mask_stable {F : Box → ℂ} (cf : Continuous F)
    (S : Selection F) (B : Mask S.roots) : ∃ q : ℤ, HasValue F B.h q := by
  exact sliceFlux_stable cf B.cont B.sep (fun x e neg => S.inside ⟨x,e⟩
    ((B.negative ⟨x,e⟩).mp neg))

/-- The mask chosen in this definition has no mathematical significance. -/
def index {F : Box → ℂ} (cf : Continuous F) (S : Selection F) : ℤ :=
  Classical.choose (mask_stable cf S (S.chooseMask cf))

theorem index_holds_for {F : Box → ℂ} (cf : Continuous F)
    (S : Selection F) {h : Box → ℝ} (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (neg : ∀ z : BaseZero F, h z.val < 0 ↔ z ∈ S.roots) :
    HasValue F h (index cf S) := by
  let B := S.chooseMask cf
  have hp : HasValue F B.h (index cf S) := Classical.choose_spec (mask_stable cf S B)
  have eq := localFlux_congr cf ch B.cont sep B.sep
    (fun x e => (neg ⟨x,e⟩).trans (B.negative ⟨x,e⟩).symm)
  unfold HasValue at hp ⊢
  filter_upwards [eq,hp] with n a b
  exact a.trans b

theorem index_holds {F : Box → ℂ} (cf : Continuous F)
    (S : Selection F) (B : Mask S.roots) :
    HasValue F B.h (index cf S) :=
  index_holds_for cf S B.cont B.sep B.negative

theorem index_empty {F : Box → ℂ} (cf : Continuous F) :
    index cf (Selection.empty F) = 0 := by
  let B : Mask (Selection.empty F).roots :=
    ⟨fun _ => 1,continuous_const,by intro z; simp [Selection.empty]⟩
  have e : HasValue F B.h 0 := by
    unfold HasValue
    filter_upwards [localFlux_zero cf B.cont (fun _ _ => by simp [B])] with n eq
    simpa using eq
  exact value_unique (index_holds cf (Selection.empty F) B) e


theorem index_no_selected {F : Box → ℂ} (cf : Continuous F) (S : Selection F)
    (none : ∀ z : BaseZero F, z ∉ S.roots) : index cf S = 0 := by
  let B : Mask S.roots :=
    ⟨fun _ => 1,continuous_const,by intro z; simp [none z]⟩
  have e : HasValue F B.h 0 := by
    unfold HasValue
    filter_upwards [localFlux_zero cf B.cont (fun _ _ => by simp [B])] with n eq
    simpa using eq
  exact value_unique (index_holds cf S B) e

theorem index_union {F : Box → ℂ} (cf : Continuous F) (S T : Selection F)
    (disj : Disjoint S.roots T.roots) :
    index cf (S.union T) = index cf S + index cf T := by
  let A := (S.union T).chooseMask cf
  let B := S.chooseMask cf
  let C := T.chooseMask cf
  have un (x : Box) (e : F x = 0) :
      A.h x < 0 ↔ B.h x < 0 ∨ C.h x < 0 := by
    change (A.h (⟨x,e⟩ : BaseZero F).val < 0 ↔
      B.h (⟨x,e⟩ : BaseZero F).val < 0 ∨ C.h (⟨x,e⟩ : BaseZero F).val < 0)
    rw [A.negative ⟨x,e⟩,B.negative ⟨x,e⟩,C.negative ⟨x,e⟩]
    rfl
  have dj (x : Box) (e : F x = 0) : ¬ (B.h x < 0 ∧ C.h x < 0) := by
    rintro ⟨b,c⟩
    exact (disjoint_left.mp disj) ((B.negative ⟨x,e⟩).mp b) ((C.negative ⟨x,e⟩).mp c)
  have e := localFlux_add cf A.cont B.cont C.cont A.sep B.sep C.sep un dj
  have val : HasValue F A.h (index cf S + index cf T) := by
    have b := index_holds cf S B
    have c := index_holds cf T C
    unfold HasValue at b c ⊢
    filter_upwards [e,b,c] with n e b c
    rw [e,b,c,Int.cast_add]
    ring
  exact value_unique (index_holds cf (S.union T) A) val

/-- A selected zero set and the residual germ on its neighborhood
determine the intrinsic index, even in the presence of unrelated
rejected boundary zeros. -/
theorem index_germ_congr {F G : Box → ℂ} (cf : Continuous F) (cg : Continuous G)
    (S : Selection F) (T : Selection G)
    (same : ∀ x, S.selected x ↔ T.selected x)
    (germ : ∀ x, S.selected x → ∀ᶠ y in 𝓝 x, F y = G y) :
    index cf S = index cg T := by
  let B := S.chooseMask cf
  let C := T.chooseMask cg
  have e := localFlux_germ_congr cf cg B.cont C.cont B.sep C.sep
    (fun x => (S.selected_iff B x).symm.trans ((same x).trans (T.selected_iff C x)))
    (fun x a => germ x ((S.selected_iff B x).mpr a))
  have val : HasValue F B.h (index cg T) := by
    have v := index_holds cg T C
    unfold HasValue at v ⊢
    filter_upwards [e,v] with n a b
    exact a.trans b
  exact value_unique (index_holds cf S B) val

/-- For the whole zero locus, when it misses the box boundary,
the intrinsic integer is the ordinary oriented boundary
argument circulation in turns. -/
theorem index_all_circulation {F : Box → ℂ} (cf : Continuous F)
    (clear : ∀ z : BaseZero F, Inside z.val) :
    circulation F = 2*π*(index cf (Selection.all clear):ℝ) := by
  let S := Selection.all clear
  let B : Mask S.roots :=
    ⟨fun _ => -1,continuous_const,by intro z; simp [S,Selection.all]⟩
  let H : Cube → ℂ := fun p => F p.2
  have cH : Continuous H := cf.comp continuous_snd
  have good (p : Cube) (e : H p = 0) : Inside p.2 := clear ⟨p.2,e⟩
  have flux : ∀ᶠ n : ℕ in atTop, localFlux F B.h n = circulation F := by
    filter_upwards [BoxWinding.initial_sum cH good,eventually_gt_atTop (0:ℕ)] with n w hn
    have e : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, faceCurl H n 0 i j) =
        BoxWinding.gridSum H n := initial_face_sum H hn
    have total := e.trans w
    simpa [localFlux,weightedSlice,maskWeight,B,H,BoxWinding.initial] using total
  obtain ⟨_,a,b⟩ := (Filter.Eventually.and flux (index_holds cf S B)).exists
  exact a.symm.trans b

end SquarePeg.AngularIndex
end
