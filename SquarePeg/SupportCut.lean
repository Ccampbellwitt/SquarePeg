import SquarePeg.SupportPairs

/-!
# From a jump of the lifted phase to one gap of a closed set

A cut may rotate along an arbitrary continuous arc of directions.
If the endpoint lifts disagree, every one of the directions is
hit. All hits can be forced into one complementary interval, even
if the closed set has infinitely many gaps.
-/

noncomputable section
namespace SquarePeg.Support
open Set Real
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- The lift with the cut at the ray of argument t. -/
def cut (t : ℝ) (z : Circle) : ℝ :=
  Complex.arg ((z / Circle.exp t * Circle.exp π : Circle) : ℂ) + t - π

theorem exp_cut (t : ℝ) (z : Circle) : Circle.exp (cut t z) = z := by
  rw [cut,Circle.exp_sub,Circle.exp_add,Circle.exp_arg,mul_right_comm,div_mul_cancel,
    mul_div_cancel_right]

theorem cut_cont {t : X → ℝ} {z : X → Circle}
    (ct : ContinuousOn t S) (cz : ContinuousOn z S)
    (avoid : ∀ x ∈ S, z x ≠ Circle.exp (t x)) :
    ContinuousOn (fun x => cut (t x) (z x)) S := by
  let w := fun x => z x / Circle.exp (t x) * Circle.exp π
  have cw : ContinuousOn w S :=
    (cz.div' (Circle.exp.continuous.comp_continuousOn ct)).mul continuousOn_const
  apply ContinuousOn.sub _ continuousOn_const
  apply ContinuousOn.add _ ct
  have v : Continuous (fun u : Circle => (u : ℂ)) := continuous_subtype_val
  intro x hx
  have slit : (w x : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun eq => ?_,(w x).coe_ne_zero⟩
    have h := Circle.exp_arg (w x)
    rw [eq] at h
    exact avoid x hx (div_eq_one.mp (mul_right_cancel
      (h.symm.trans (one_mul (Circle.exp π)).symm)))
  exact (Complex.continuousAt_arg slit).comp_continuousWithinAt (f := fun y => (w y : ℂ)) (x := x)
    ((v.comp_continuousOn cw) x hx)

theorem constant_exp (conn : IsPreconnected S) {l : X → ℝ} (cl : ContinuousOn l S)
    {v : Circle} (e : ∀ x ∈ S, Circle.exp (l x) = v)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : l x = l y := by
  apply (T2Space.isSeparatedMap Circle.exp).eqOn_of_comp_eqOn
    isLocalHomeomorph_circleExp.isLocallyInjective conn cl
    (continuousOn_const (c := l y)) _ hy rfl hx
  exact fun w hw => (e w hw).trans (e y hy).symm

/-- Avoiding the entire quarter keeps the endpoint correction fixed
as the cut moves from one positive axis to the other. -/
theorem cut_fixed {z : Circle} (avoid : ∀ t ∈ Icc 0 (π/2), z ≠ Circle.exp t)
    {t : ℝ} (ht : t ∈ Icc 0 (π/2)) : cut t z = cut 0 z :=
  constant_exp isPreconnected_Icc
    (cut_cont continuousOn_id continuousOn_const avoid) (fun r _ => exp_cut r z)
    ht ⟨le_rfl,by positivity⟩

/-- A single change of lift forces all of the prescribed directions. -/
theorem quarter_hit (conn : IsPreconnected S) {z : X → Circle} {l : X → ℝ}
    (cz : ContinuousOn z S) (cl : ContinuousOn l S)
    {u : Circle} (e : ∀ p ∈ S, Circle.exp (l p) = u / z p)
    {x y} (hx : x ∈ S) (hy : y ∈ S)
    (ax : ∀ t ∈ Icc 0 (π/2), z x ≠ Circle.exp t)
    (ay : ∀ t ∈ Icc 0 (π/2), z y ≠ Circle.exp t)
    (diff : l x + cut 0 (z x) ≠ l y + cut 0 (z y))
    {t} (ht : t ∈ Icc 0 (π/2)) : ∃ p ∈ S, z p = Circle.exp t := by
  by_contra! no
  have ct := cut_cont (continuousOn_const (c := t)) cz no
  have cx := constant_exp (v := u) conn (cl.add ct)
    (fun p hp => by rw [Circle.exp_add,e p hp,exp_cut,div_mul_cancel]) hx hy
  rw [cut_fixed ax ht,cut_fixed ay ht] at cx
  exact diff cx

/-- One complementary interval of a closed mark set carries a
nonzero lift change. -/
theorem one_gap {T : Set I} (kt : IsClosed T) (z : (0:I) ∈ T) (o : (1:I) ∈ T)
    {f : I → ℝ} (cf : ContinuousOn f T) {u : Circle}
    (ef : ∀ x ∈ T, Circle.exp (f x) = u) (diff : f 0 ≠ f 1) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ (∀ t ∈ Ioo x y, t ∉ T) ∧ f x ≠ f y := by
  let L := T ∩ f ⁻¹' {f 0}
  have cl : IsClosed L := cf.preimage_isClosed_of_isClosed kt isClosed_singleton
  obtain ⟨x,⟨hx,ex⟩,last⟩ := cl.isCompact.exists_isGreatest ⟨0,z,rfl⟩
  change f x = f 0 at ex
  let R := (T ∩ (fun t => |f t - f 0|) ⁻¹' Ici (2*π)) ∩ Ici x
  have cr : IsClosed R :=
    ((cf.sub continuousOn_const).abs.preimage_isClosed_of_isClosed kt isClosed_Ici).inter
      isClosed_Ici
  have far (t : I) (ht : t ∈ T) (ne : f t ≠ f 0) : 2*π ≤ |f t - f 0| := by
    by_contra! close
    have eq := (ef _ ht).trans (ef _ z).symm
    obtain ⟨a,b⟩ := abs_lt.mp close
    rcases lt_or_gt_of_ne ne with h|h
    · exact ChordAngle.apart h (by linarith) eq.symm
    · exact ChordAngle.apart h (by linarith) eq
  obtain ⟨y,⟨⟨hy,ey⟩,le⟩,first⟩ :=
    cr.isCompact.exists_isLeast ⟨1,⟨o,far _ o diff.symm⟩,show x ≤ (1:I) from le_top⟩
  have ne : f x ≠ f y := by
    intro e
    change 2*π ≤ |f y - f 0| at ey
    rw [← e,ex,sub_self,abs_zero] at ey
    exact not_le.mpr two_pi_pos ey
  refine ⟨x,hx,y,hy,lt_of_le_of_ne le (fun e => ne (congrArg f e)),?_,ne⟩
  intro t h ht
  have nt : f t ≠ f 0 := fun e => not_le.mpr h.1 (last ⟨ht,e⟩)
  exact not_le.mpr h.2 (first ⟨⟨ht,far _ ht nt⟩,le_of_lt h.1⟩)

end SquarePeg.Support
