import SquarePeg.PairedDepthsExcursionOrder
import SquarePeg.PairedDepthsShiftPassage

/-!
# The signed action gap on a fixed-shift excursion

Write the inner and outer marks as offsets y and u from s,t.
The true inner equation is u = M(y) = y - earlierHeight(y).
In these coordinates the transverse derivative is the negative
of the outer gap. Increasing u moves the outer marks inwards.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftLine
open Set

variable {f g F G : ℝ → ℝ} {s t a b : ℝ}

def surface (F G : ℝ → ℝ) (s t y u : ℝ) :=
  F (s-u) - F (s-y) + (G (t-u) - G (t-y)) + ((t-s)^2-(y-u)^2)/2

def returning (f g : ℝ → ℝ) (s t u : ℝ) :=
  u + earlierHeight f g s t u

theorem graph_action (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (s t : ℝ) :
    GraphAction (surface F G s t) (retreatGap f g s t) (returning f g s t) := by
  have cF := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  have cG := continuous_iff_continuousAt.mpr fun z => (j z).continuousAt
  refine ⟨by unfold surface; fun_prop,by unfold retreatGap; fun_prop,?_,?_⟩
  · intro y u
    have a := ((e (s-y)).comp y ((hasDerivAt_id' y).const_sub s)).const_sub (F (s-u))
    have b := ((j (t-y)).comp y ((hasDerivAt_id' y).const_sub t)).const_sub (G (t-u))
    have c := ((((hasDerivAt_id' y).sub_const u).pow 2).const_sub ((t-s)^2)).div_const 2
    convert (a.add b).add c using 1
    unfold retreatGap
    ring
  intro y u
  have a := ((e (s-u)).comp u ((hasDerivAt_id' u).const_sub s)).sub_const (F (s-y))
  have b := ((j (t-u)).comp u ((hasDerivAt_id' u).const_sub t)).sub_const (G (t-y))
  have c := ((((hasDerivAt_id' u).const_sub y).pow 2).const_sub ((t-s)^2)).div_const 2
  convert (a.add b).add c using 1
  unfold returning earlierHeight
  ring

theorem surface_identity (f g F G : ℝ → ℝ) (s t y : ℝ) :
    surface F G s t y (retreatGap f g s t y) =
      depthAction F G (placement f g s t y) := by
  have h : retreatGap f g s t y = y - earlierHeight f g s t y := by
    unfold retreatGap earlierHeight
    ring
  simp only [surface,h,depthAction,jointMass,placement,sub_sub_cancel,add_sub_cancel_right]
  rw [show s-(y-earlierHeight f g s t y) = s-y+earlierHeight f g s t y by ring,
      show t-(y-earlierHeight f g s t y) = t-y+earlierHeight f g s t y by ring]
  ring

theorem returning_identity (f g : ℝ → ℝ) (s t y : ℝ) :
    returning f g s t (retreatGap f g s t y) - y = A f g s t y + B f g s t y := by
  rw [sum]
  unfold returning earlierResidual retreatGap earlierHeight
  rw [show s-(y-f (s-y)-g (t-y)) = s-y+(f (s-y)+g (t-y)) by ring,
      show t-(y-f (s-y)-g (t-y)) = t-y+(f (s-y)+g (t-y)) by ring]
  ring

/-- As y increases through a negative excursion, the action increment
and the increment of the outer offset have the same strict sign. -/
theorem negative_order (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ab : a < b) (ra : A f g s t a + B f g s t a = 0)
    (rb : A f g s t b + B f g s t b = 0)
    (n : ∀ x ∈ Ioo a b, A f g s t x + B f g s t x < 0) :
    0 < (depthAction F G (placement f g s t b) - depthAction F G (placement f g s t a)) *
      (retreatGap f g s t b - retreatGap f g s t a) := by
  rw [← surface_identity,← surface_identity]
  apply (graph_action cf cg e j s t).positive_order ab
  · exact sub_eq_zero.mp ((returning_identity _ _ _ _ _).trans ra)
  · exact sub_eq_zero.mp ((returning_identity _ _ _ _ _).trans rb)
  exact fun x hx => sub_neg.mp ((returning_identity _ _ _ _ _).trans_lt (n x hx))

theorem positive_order (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ab : a < b) (ra : A f g s t a + B f g s t a = 0)
    (rb : A f g s t b + B f g s t b = 0)
    (p : ∀ x ∈ Ioo a b, 0 < A f g s t x + B f g s t x) :
    (depthAction F G (placement f g s t b) - depthAction F G (placement f g s t a)) *
      (retreatGap f g s t b - retreatGap f g s t a) < 0 := by
  rw [← surface_identity,← surface_identity]
  apply (graph_action cf cg e j s t).negative_order ab
  · exact sub_eq_zero.mp ((returning_identity _ _ _ _ _).trans ra)
  · exact sub_eq_zero.mp ((returning_identity _ _ _ _ _).trans rb)
  exact fun x hx => sub_pos.mp ((p x hx).trans_eq (returning_identity _ _ _ _ _).symm)

end SquarePeg.ArcReturn.PairedDepths.ShiftLine
end
