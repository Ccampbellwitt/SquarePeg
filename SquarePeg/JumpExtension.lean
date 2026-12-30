import SquarePeg.JumpPotential
import Mathlib.Analysis.Convex.Basic

/-!
# The index of an arbitrary clopen part of a scalar zero locus

Extend the prescribed integer jump continuously as a real function.
A circle lift then gives integer readings on the two closed sides.
The domain can be noncompact.
-/
noncomputable section
namespace SquarePeg.LocalDegree
open Set Real
open scoped unitInterval

def Liftable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ z : X → Circle, Continuous z → ∃ l : X → ℝ, Continuous l ∧ ∀ x, Circle.exp (l x) = z x

variable {X : Type*} [MetricSpace X] {r : X → ℝ}

theorem convex_liftable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (c : Convex ℝ D) (p : D) : Liftable D := by
  let H : I × D → D := fun z =>
    ⟨(1-z.1.val) • z.2.val + z.1.val • p.val, c z.2.property p.property
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel ..)⟩
  apply Exchange.contraction_lift H (by unfold H; fun_prop) p
  · intro x; ext; simp [H]
  · intro x; ext; simp [H]

private theorem integers {f : X → ℝ} (hf : Continuous f) {S : Set X}
    (he : ∀ x ∈ S, Circle.exp (f x) = 1) :
    ∃ n : X → ℤ, ContinuousOn n S ∧ ∀ x ∈ S, f x = n x * (2 * π) := by
  classical
  choose a ha using fun x : S => Circle.exp_eq_one.mp (he x x.property)
  let n := fun x => if h : x ∈ S then a ⟨x,h⟩ else 0
  have hn (x) (hx : x ∈ S) : f x = n x * (2 * π) := by
    simpa only [n,dif_pos hx] using ha ⟨x,hx⟩
  refine ⟨n,continuousOn_iff_continuous_restrict.mpr ?_,hn⟩
  apply Int.isClosedEmbedding_coe_real.toIsEmbedding.continuous_iff.mpr
  apply ((hf.comp (continuous_subtype_val (p := fun x => x ∈ S))).div_const (2*π)).congr
  intro x
  change f x / (2*π) = (n x : ℝ)
  rw [hn x x.property, mul_div_cancel_right₀ _ two_pi_pos.ne']

/-- It suffices to lift the phase of the specified jump. This also
works on a cylinder where arbitrary circle maps need not lift. -/
theorem realize_by [NormalSpace X] (hr : Continuous r)
    {j : Zeros r → ℤ} (cj : Continuous j)
    (lift : ∀ w : C(X,ℝ), (∀ z : Zeros r, w z = (j z : ℝ)) →
      ∀ F : X → Circle, Continuous F →
        (∀ x, F x = if r x ≤ 0 then 1 else Circle.exp (2*π*w x)) →
        ∃ l : X → ℝ, Continuous l ∧ ∀ x, Circle.exp (l x) = F x) :
    ∃ P : Potential r, ∀ z, P.jump z = j z := by
  have closed : IsClosed {x | r x = 0} := isClosed_eq hr continuous_const
  obtain ⟨w,hw⟩ := ContinuousMap.exists_restrict_eq closed
    (⟨fun z => (j z : ℝ), Int.isClosedEmbedding_coe_real.continuous.comp cj⟩ : C({x | r x = 0},ℝ))
  have eq (z : Zeros r) : w z = (j z : ℝ) := DFunLike.congr_fun hw z
  let F := fun x => if r x ≤ 0 then (1 : Circle) else Circle.exp (2*π*w x)
  have glue (x) (e : r x = 0) : 1 = Circle.exp (2*π*w x) := by
    rw [show w x = (j ⟨x,e⟩ : ℝ) from eq ⟨x,e⟩,Circle.exp_two_pi_mul_int]
  have c : Continuous F := continuous_if_le hr continuous_const continuousOn_const
    (Circle.exp.continuous.comp (continuous_const.mul w.continuous)).continuousOn glue
  obtain ⟨l,cl,el⟩ := lift w eq F c (fun _ => rfl)
  obtain ⟨a,ca,ea⟩ := integers (S := {x | r x ≤ 0}) cl (fun x hx =>
    (el x).trans (if_pos hx))
  obtain ⟨b,cb,eb⟩ := integers (S := {x | 0 ≤ r x})
    (cl.sub ((continuous_const (y := 2*π)).mul w.continuous)) (by
      intro x hx
      simp only [Pi.sub_apply, Circle.exp_sub,el]
      apply div_eq_one.mpr
      unfold F
      split
      · exact glue x (le_antisymm (by assumption) hx)
      rfl)
  refine ⟨⟨a,b,ca,cb⟩,?_⟩
  intro z
  have e := eb z z.property.ge
  change l z - 2*π*w z = (b z : ℝ) * (2*π) at e
  rw [ea z z.property.le,eq] at e
  change a z - b z = j z
  suffices h : ((a z - b z : ℤ) : ℝ) = (j z : ℝ) by exact_mod_cast h
  rw [Int.cast_sub]
  apply mul_right_cancel₀ two_pi_pos.ne'
  linarith

theorem Liftable.realize [NormalSpace X] (h : Liftable X) (hr : Continuous r)
    {j : Zeros r → ℤ} (cj : Continuous j) :
    ∃ P : Potential r, ∀ z, P.jump z = j z := by
  exact realize_by hr cj fun _ _ F c _ => h F c

end SquarePeg.LocalDegree
