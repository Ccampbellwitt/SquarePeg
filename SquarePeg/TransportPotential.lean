import SquarePeg.TransportGap
import SquarePeg.TransportCarry

/-! Evaluate a localized index directly from one calibrated pair of charts. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

open LocalDegree

/-- The two chart readings use one common lift along the whole comparison. -/
theorem evaluate (h : Calibrated a) (c : Continuous W)
    (p : ∀ x, W x ≠ γ d) (q : ∀ x, W x ≠ γ z)
    (b : 0 ≤ a.ρ (W 0)) (f : 0 ≤ a.ρ (W 1)) :
    ∃ P : Potential (residual a W),
      (P.index 0 1 : ℝ) = score a W z - score a W d ∧
      ∀ x : Zeros (residual a W), (P.jump x : ℝ) =
        inside a W d z x - outside a W d z x := by
  have rd : Clear (fun x => W x - γ d) :=
    ⟨c.sub continuous_const,fun x => sub_ne_zero.mpr (p x)⟩
  have rz : Clear (fun x => W x - γ z) :=
    ⟨c.sub continuous_const,fun x => sub_ne_zero.mpr (q x)⟩
  obtain ⟨v,cv⟩ := rd.lift
  obtain ⟨u,cu⟩ := rz.lift
  let l := fun x => (u x - v x)/(2*π)
  have cl : Continuous l := (cu.1.sub cv.1).div_const _
  let i := fun x => inside a W d z x - l x
  let o := fun x => outside a W d z x - l x
  have k : ∀ x ∈ {x | residual a W x ≤ 0}, ∃ j : ℤ, i x = j := by
    intro x m
    apply integer_shift
    rw [inside_exp h m (p x) (q x),Circle.exp_sub,cu.2,cv.2]
  have m : ∀ x ∈ {x | 0 ≤ residual a W x}, ∃ j : ℤ, o x = j := by
    intro x e
    apply integer_shift
    rw [outside_exp e (p x) (q x),Circle.exp_sub,cu.2,cv.2]
  obtain ⟨ai,ao⟩ := readings (a := a) c p q
  let P : Potential (residual a W) :=
    ⟨fun x => near (i x),fun x => near (o x),discrete (ai.sub cl.continuousOn) k,
      discrete (ao.sub cl.continuousOn) m⟩
  refine ⟨P,?_,?_⟩
  · rw [Potential.index,P.value_neg (neg_nonpos.mpr b),P.value_neg (neg_nonpos.mpr f),
      Int.cast_sub]
    change (near (i 0) : ℝ) - (near (i 1) : ℝ) = _
    rw [near_int k _ (neg_nonpos.mpr b),near_int k _ (neg_nonpos.mpr f),
      score,score,around,around,cu.eval,cv.eval]
    unfold i inside l
    ring
  intro x
  rw [Potential.jump,Int.cast_sub]
  change (near (i x) : ℝ) - (near (o x) : ℝ) = _
  rw [near_int k _ x.property.le,near_int m _ x.property.ge]
  unfold i o
  ring

end SquarePeg.Transport
