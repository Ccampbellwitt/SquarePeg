import SquarePeg.JumpWeight
import SquarePeg.JumpLift
import Mathlib.Topology.SeparatedMap

/-!
# An index carried by the genuine encounters along a comparison

No subdivision of the zero set is needed. A jump may vanish at
some zeros, including either endpoint. The normalized real weight
is zero there and only its values at zeros affect the obstruction.
-/
noncomputable section
namespace SquarePeg.LocalDegree.Potential
open Set Real SidePasting RelativePhase
open scoped unitInterval

variable {X : Type*} [MetricSpace X] {r : X → ℝ}
    (P : Potential r) {p q : X}

theorem essential [PreconnectedSpace X] (hr : Continuous r)
    (ne : P.index p q ≠ 0) {w : X → ℝ} (hw : Continuous w)
    (hp : w p = 0) (hq : w q = 0) (j : ∀ z : Zeros r, w z = (P.jump z : ℝ)) :
    Essential {p,q} (fun x => Circle.exp (2*π*takePos r w x)) := by
  let L := fun x => if r x ≤ 0 then (P.neg x : ℝ) else (P.pos x : ℝ) + w x
  have cl : Continuous L := by
    apply continuous_if_le hr continuous_const
      (Int.isClosedEmbedding_coe_real.continuous.comp_continuousOn P.cn)
      ((Int.isClosedEmbedding_coe_real.continuous.comp_continuousOn P.cp).add hw.continuousOn)
    intro x hx
    have e := j ⟨x,hx⟩
    change w x = ((P.neg x - P.pos x : ℤ) : ℝ) at e
    change (P.neg x : ℝ) = P.pos x + w x
    rw [e,Int.cast_sub]
    ring
  have el (x) : Circle.exp (2*π*L x) = Circle.exp (2*π*takePos r w x) := by
    rcases le_or_gt (r x) 0 with h|h
    · simp [L,takePos,h,not_lt.mpr h,Circle.exp_two_pi_mul_int]
    simp [L,takePos,h,not_le.mpr h,mul_add,Circle.exp_add,Circle.exp_two_pi_mul_int]
  have v (x) (h : w x = 0) : L x = (P.value x : ℝ) := by
    unfold L value
    split <;> simp [h]
  rintro ⟨l,hl,he,hz⟩
  let d := fun x => 2*π*L x - l x
  have cd : Continuous d := (continuous_const.mul cl).sub hl
  have ed (x) : Circle.exp (d x) = 1 := by
    rw [show d x = 2*π*L x - l x from rfl,Circle.exp_sub,el,he,div_self']
  have k : d = fun _ => d q := by
    apply (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
      isLocalHomeomorph_circleExp.isLocallyInjective cd continuous_const _ q rfl
    exact funext fun x => (ed x).trans (ed q).symm
  have eq := congrFun k p
  simp only [d,hz p (by simp),hz q (by simp),sub_zero,v p hp,v q hq] at eq
  have e := mul_left_cancel₀ two_pi_pos.ne' eq
  exact ne (sub_eq_zero.mpr (by exact_mod_cast e))

theorem witness [CompactSpace X] [PreconnectedSpace X]
    (hr : Continuous r) (ne : P.index p q ≠ 0)
    (out : ∀ z : Zeros r, z.val ∈ ({p,q} : Set X) → P.jump z = 0) :
    ∃ w : X → ℝ, Continuous w ∧ w p = 0 ∧ w q = 0 ∧
      (∀ z : Zeros r, w z = (P.jump z : ℝ)) ∧
      Essential {p,q} (fun x => Circle.exp (2*π*takePos r w x)) := by
  have closed : IsClosed {x | r x = 0} := isClosed_eq hr continuous_const
  letI : CompactSpace (Zeros r) := isCompact_iff_compactSpace.mp closed.isCompact
  let S := {z | P.jump z ≠ 0}
  have cs : IsClosed S := (isOpen_discrete {0}).isClosed_compl.preimage P.continuous_jump
  have dis : Disjoint ({p,q} : Set X) (Subtype.val '' S) := by
    apply disjoint_left.mpr
    rintro _ x ⟨z,hz,rfl⟩
    exact hz (out z x)
  obtain ⟨u,hu⟩ := ContinuousMap.exists_restrict_eq closed
    (⟨fun z => (P.jump z : ℝ), Int.isClosedEmbedding_coe_real.continuous.comp
      P.continuous_jump⟩ : C({x | r x = 0},ℝ))
  obtain ⟨v,v0,v1,_⟩ := exists_continuous_zero_one_of_isClosed
    ((finite_singleton q).insert p).isClosed
    (cs.isCompact.image continuous_subtype_val).isClosed dis
  let w := fun x => u x * v x
  have hw : Continuous w := u.continuous.mul v.continuous
  have hp : w p = 0 := by simp [w,v0 (show p ∈ ({p,q} : Set X) by simp)]
  have hq : w q = 0 := by simp [w,v0 (show q ∈ ({p,q} : Set X) by simp)]
  have j (z : Zeros r) : w z = (P.jump z : ℝ) := by
    have eq : u z = (P.jump z : ℝ) := DFunLike.congr_fun hu z
    by_cases h : P.jump z = 0
    · simp [w,eq,h]
    rw [show w z = u z * v z from rfl,eq,show v z = 1 from v1 ⟨z,h,rfl⟩,mul_one]
  exact ⟨w,hw,hp,hq,j,P.essential hr ne hw hp hq j⟩

end SquarePeg.LocalDegree.Potential
