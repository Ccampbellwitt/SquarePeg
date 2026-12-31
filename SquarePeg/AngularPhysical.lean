import SquarePeg.AngularIndex
import SquarePeg.PhysicalCells

/-! Compare the intrinsic selected-zero angular index to the earlier
physical-side row index whenever the half-locus label is available.
The comparison uses locality, not a global gate extension for an
arbitrary selected zero set. -/

noncomputable section
namespace SquarePeg.AngularIndex
open Set Filter Real Grid DiagonalMeans BoxWinding LocalDegree FoldTransport
  PhysicalSideIndex PhysicalWinding PhysicalCells
open scoped unitInterval Topology Classical

def zeroKept (D : Collar) (z : BaseZero (raw D)) : Kept D :=
  ⟨⟨z.val,congrArg Complex.re z.property⟩,(congrArg Complex.im z.property).ge⟩

theorem zeroKept_cont (D : Collar) : Continuous (zeroKept D) := by
  have c : Continuous (fun z : BaseZero (raw D) => z.val) := continuous_subtype_val
  have f : Continuous (fun z : BaseZero (raw D) =>
      (⟨z.val,congrArg Complex.re z.property⟩ : Zeros D.f)) := c.subtype_mk _
  exact f.subtype_mk _

variable {D : Collar} (L : Label D)

def physicalLayer (k : ℤ) (nk : k ≠ 0) : Selection (raw D) where
  roots := {z | L.m (zeroKept D z) = k}
  clopen := (isClopen_discrete ({k} : Set ℤ)).preimage (L.cm.comp (zeroKept_cont D))
  inside z m := by
    let y := zeroKept D z
    have eq : L.m y = k := m
    have g : D.g z.val = 0 := congrArg Complex.im z.property
    exact ⟨fun e => nk (eq.symm.trans (L.walls y (.inl e))),
      fun e => nk (eq.symm.trans (L.walls y (.inr e))),
      fun e => (D.bottom y.val e).ne g,
      fun e => nk (eq.symm.trans (L.rim y e g))⟩

variable {L} {k : ℤ}

theorem physicalLayer_selected (B : Gate L k) (nk : k ≠ 0) (x : Window) :
    (physicalLayer L k nk).selected x ↔ B.pair x = 0 := by
  constructor
  · rintro ⟨e,m⟩
    have f : D.f x = 0 := congrArg Complex.re e
    have g : D.g x = 0 := congrArg Complex.im e
    exact (B.joint_zero x).mpr ⟨f,g,m⟩
  · intro e
    obtain ⟨f,g,m⟩ := (B.joint_zero x).mp e
    exact ⟨Complex.ext f g,m⟩

theorem physicalGate_clear (B : Gate L k) (nk : k ≠ 0) (z : BaseZero B.pair) : Inside z.val := by
  obtain ⟨f,g,m⟩ := (B.joint_zero z.val).mp z.property
  exact (physicalLayer L k nk).inside ⟨z.val,Complex.ext f g⟩ m

theorem physicalLayer_index (B : Gate L k) (nk : k ≠ 0) :
    index (continuous_raw D) (physicalLayer L k nk) = (layer L k nk).index := by
  let S := physicalLayer L k nk
  let T := Selection.all (physicalGate_clear B nk)
  have same (x : Window) : S.selected x ↔ T.selected x := by
    rw [show S.selected x ↔ B.pair x = 0 from physicalLayer_selected B nk x]
    constructor
    · intro h
      exact ⟨h,mem_univ _⟩
    · rintro ⟨h,_⟩
      exact h
  have near (x : Window) (h : S.selected x) : ∀ᶠ y in 𝓝 x, raw D y = B.pair y :=
    (PhysicalCells.unchanged B ((physicalLayer_selected B nk x).mp h)).mono fun _ e => e.symm
  have eq := index_germ_congr (continuous_raw D) B.continuous S T same near
  have w := (index_all_circulation B.continuous (physicalGate_clear B nk)).symm.trans
    (B.circulation_eq nk)
  have e : index B.continuous T = (layer L k nk).index := by
    have v : (index B.continuous T : ℝ) = ((layer L k nk).index : ℝ) :=
      mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) w
    exact Int.cast_injective v
  exact eq.trans e

end SquarePeg.AngularIndex
end
