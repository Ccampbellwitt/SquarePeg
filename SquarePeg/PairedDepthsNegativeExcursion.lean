import SquarePeg.PairedDepthsShiftAction

/-! # The original outer pair stays to one side of the moving pair -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftLine
open Set

structure Excursion (f g : ℝ → ℝ) (s t a b : ℝ) : Prop where
  lt : a < b
  start : A f g s t a + B f g s t a = 0
  finish : A f g s t b + B f g s t b = 0
  opposite : A f g s t a * A f g s t b < 0
  neg : ∀ y ∈ Ioo a b, A f g s t y + B f g s t y < 0

variable {f g F G : ℝ → ℝ} {s t a b h H : ℝ}

theorem InsideRun.excursion (d : InsideRun f g s t h H) :
    ∃ a b, h < a ∧ b < H ∧ Excursion f g s t a b ∧
      SignArc (-(A f g s t)) (-(B f g s t)) a b := by
  obtain ⟨a,b,x,y,z,u,v,w,g,k⟩ := d
  exact ⟨a,b,x,z,⟨y,u,v,w,g⟩,k⟩

namespace Excursion

theorem returns (d : Excursion f g s t a b) :
    returning f g s t (retreatGap f g s t a) = a ∧
      returning f g s t (retreatGap f g s t b) = b :=
  ⟨sub_eq_zero.mp ((returning_identity _ _ _ _ _).trans d.start),
    sub_eq_zero.mp ((returning_identity _ _ _ _ _).trans d.finish)⟩

theorem ne (d : Excursion f g s t a b) : retreatGap f g s t a ≠ retreatGap f g s t b := by
  intro e
  exact d.lt.ne (d.returns.1.symm.trans ((congrArg (returning f g s t) e).trans d.returns.2))

theorem nonpos (d : Excursion f g s t a b) {y : ℝ} (hy : y ∈ Icc a b) :
    returning f g s t (retreatGap f g s t y) ≤ y := by
  rcases hy.1.eq_or_lt with rfl|lt
  · exact d.returns.1.le
  rcases hy.2.eq_or_lt with rfl|gt
  · exact d.returns.2.le
  exact (sub_neg.mp ((returning_identity _ _ _ _ _).trans_lt (d.neg y ⟨lt,gt⟩))).le

theorem side (d : Excursion f g s t a b) (cf : Continuous f) (cg : Continuous g)
    (bd : b < f s + g t) :
    (∀ y ∈ Icc a b, retreatGap f g s t y < 0) ∨
      (∀ y ∈ Icc a b, 0 < retreatGap f g s t y) := by
  have c : Continuous (retreatGap f g s t) := by unfold retreatGap; fun_prop
  by_contra! both
  obtain ⟨⟨u,hu,up⟩,⟨v,hv,vn⟩⟩ := both
  obtain ⟨y,hy,eq⟩ := isPreconnected_Icc.intermediate_value hv hu c.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨vn,up⟩)
  have z := (d.nonpos hy).trans_lt (hy.2.trans_lt bd)
  rw [eq] at z
  simp [returning,earlierHeight] at z

/-- The action at the original outer marks is strictly monotone here. -/
theorem reference_action (d : Excursion f g s t a b) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (bd : b < f s + g t) :
    StrictMonoOn (fun y => depthAction F G (s,t,y)) (Icc a b) ∨
      StrictAntiOn (fun y => depthAction F G (s,t,y)) (Icc a b) := by
  have c : Continuous (fun y => depthAction F G (s,t,y)) :=
    continuous_iff_continuousAt.mpr fun y => (action_retreat_deriv e j s t y).continuousAt
  rcases d.side cf cg bd with n|p
  · exact .inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) c.continuousOn
      fun x hx => (neg_pos.mpr (n x (interior_subset hx))).trans_eq
        (action_retreat_deriv e j s t x).deriv.symm)
  exact .inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) c.continuousOn
    fun x hx => (action_retreat_deriv e j s t x).deriv.trans_lt
      (neg_neg_of_pos (p x (interior_subset hx))))

theorem covers (d : Excursion f g s t a b) (cf : Continuous f) (cg : Continuous g)
    {u : ℝ} (hu : u ∈ uIcc (retreatGap f g s t a) (retreatGap f g s t b)) :
    ∃ y ∈ Icc a b, retreatGap f g s t y = u ∧ returning f g s t u ≤ y := by
  have c : Continuous (retreatGap f g s t) := by unfold retreatGap; fun_prop
  obtain ⟨y,hy,rfl⟩ := intermediate_value_uIcc c.continuousOn hu
  rw [uIcc_of_le d.lt.le] at hy
  exact ⟨y,hy,rfl,d.nonpos hy⟩

/-- Every additional stationary point on the open outer interval
has both inner marks strictly later than those at either endpoint. -/
theorem extra (d : Excursion f g s t a b) (cf : Continuous f) (cg : Continuous g)
    {u : ℝ} (hu : u ∈ uIcc (retreatGap f g s t a) (retreatGap f g s t b))
    (na : u ≠ retreatGap f g s t a) (nb : u ≠ retreatGap f g s t b)
    (root : retreatGap f g s t (returning f g s t u) = u) :
    returning f g s t u < a := by
  obtain ⟨y,hy,_,h⟩ := d.covers cf cg hu
  by_contra! le
  have i : returning f g s t u ∈ Ioo a b :=
    ⟨le.lt_of_ne (fun eq => na (root.symm.trans (congrArg _ eq.symm))),
      (h.trans hy.2).lt_of_ne (fun eq => nb (root.symm.trans (congrArg _ eq)))⟩
  have n := (returning_identity _ _ _ _ _).trans_lt (d.neg _ i)
  rw [root,sub_self] at n
  exact n.false

end Excursion
end SquarePeg.ArcReturn.PairedDepths.ShiftLine
end
