import SquarePeg.EncounterCoordinates
import SquarePeg.BandLift
import Mathlib.Topology.SeparatedMap

/-! Only pointwise calibrated lifts are needed on the three moving arcs. -/
noncomputable section
namespace SquarePeg.Encounter
open Set Real AlignedIncidence
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

private theorem ends_cont {g : X × I → Circle} (cg : Continuous g)
    {f : X → I → ℝ} (cf : ∀ x, Continuous (f x))
    (lift : ∀ x s, Circle.exp (f x s) = g (x,s)) {a : ℝ} (start : ∀ x, f x 0 = a) :
    Continuous fun x => f x 1 := by
  let u := fun p => g p / Circle.exp a
  have cu : Continuous u := cg.div' continuous_const
  obtain ⟨l,cl,e,h,c⟩ := Exchange.path_family_lift u cu (fun x => by
    simp [u,← lift x 0,start x])
  have eq (x) : f x = fun s => l x s + a := by
    apply (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
      isLocalHomeomorph_circleExp.isLocallyInjective (cf x)
        ((cl x).add continuous_const) _ 0
    · simp [start,h]
    · funext s
      simp only [Function.comp_apply,lift,Circle.exp_add,e,u,div_mul_cancel]
  exact (c.add (continuous_const (y := a))).congr (fun x => (congrFun (eq x) 1).symm)

/-- Normalize at the moving start and follow the lift to the moving
end. The start and end may coincide on some parameter slices. -/
theorem angle_cont {f : X → ℝ → ℝ} {z : X × ℝ → ℂ} {u v : X → ℝ} {a : ℝ}
    (cu : Continuous u) (cv : Continuous v) (uv : ∀ x, u x ≤ v x)
    (cz : Continuous z) (nz : ∀ x s, s ∈ Icc (u x) (v x) → z (x,s) ≠ 0)
    (cf : ∀ x, ContinuousOn (f x) (Icc (u x) (v x)))
    (start : ∀ x, f x (u x) = a)
    (lift : ∀ x s, s ∈ Icc (u x) (v x) → Circle.exp (2*π*f x s) = bearing (z (x,s))) :
    Continuous fun x => f x (v x) := by
  let j := fun p : X × I => u p.1 + (p.2:ℝ)*(v p.1-u p.1)
  have cj : Continuous j := (cu.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).mul ((cv.sub cu).comp continuous_fst))
  have m (p : X × I) : j p ∈ Icc (u p.1) (v p.1) := by
    have k := sub_nonneg.mpr (uv p.1)
    exact ⟨le_add_of_nonneg_right (mul_nonneg p.2.property.1 k),
      by unfold j; linarith [mul_le_of_le_one_left k p.2.property.2]⟩
  have c := continuous_bearing (cz.comp (continuous_fst.prodMk cj))
    (fun p => nz p.1 _ (m p))
  have t := ends_cont c (f := fun x r => 2*π*f x (j (x,r)))
    (fun x => continuous_const.mul ((cf x).comp_continuous
      (cj.comp (continuous_const.prodMk continuous_id)) (fun r => m (x,r))))
    (fun x r => lift x _ (m (x,r))) (a := 2*π*a) (fun x => by simp [j,start])
  apply (t.div_const (2*π)).congr
  intro x
  simp [j,mul_div_cancel_left₀ _ two_pi_pos.ne']

end SquarePeg.Encounter
