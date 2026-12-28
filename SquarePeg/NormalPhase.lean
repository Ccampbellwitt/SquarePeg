import SquarePeg.DirectedChordDegree

/-!
# Transporting a chord test to a normal direction

Suppose a family of ordered chords varies continuously and makes
a nonnegative scalar product with a chosen unit direction. The
test on its endpoint parameters differs by a real argument from
the test on a parameter half-turn indexed by that unit direction
(up to reversing the indexing). No continuous choice of an
extreme point is used.
-/

noncomputable section
namespace SquarePeg.Support
open Set Real Exchange ChordAngle RelativePhase AlignedIncidence
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]
  {γ : Circle → ℂ} {q c n : X → Circle}

theorem continuous_coe {q : X → Circle} (hq : Continuous q) :
    Continuous (fun x => (q x : ℂ)) := continuous_subtype_val.comp hq

/-- A continuous open turn on any family of distinct endpoints. -/
theorem chord_gap (hq : Continuous q) (hc : Continuous c) (ne : ∀ x, q x ≠ c x) :
    ∃ d : X → ℝ, Continuous d ∧ ∀ x, d x ∈ Ioo 0 (2*π) ∧
      q x * Circle.exp (d x) = c x := by
  let w := fun x => (c x / q x) / Circle.exp π
  have cw : Continuous w := (hc.div' hq).div' continuous_const
  have slit (x : X) : (w x : ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨fun e => ?_,(w x).coe_ne_zero⟩
    have eq := Circle.exp_arg (w x)
    rw [e] at eq
    have a : c x / q x = 1 := by
      rw [show c x / q x = Circle.exp π * Circle.exp π from
        (div_eq_iff_eq_mul.mp eq.symm),← Circle.exp_add,← two_mul,Circle.exp_two_pi]
    exact ne x (div_eq_one.mp a).symm
  refine ⟨fun x => Complex.arg (w x : ℂ) + π,Continuous.add ?_ continuous_const,fun x => ?_⟩
  · apply continuous_iff_continuousAt.mpr
    exact fun x => ContinuousAt.comp' (f := fun x => (w x : ℂ)) (x := x) (Complex.continuousAt_arg (slit x)) (continuous_coe cw).continuousAt
  · have ha := Complex.arg_mem_Ioc (w x)
    have lt := lt_of_le_of_ne ha.2 (Complex.mem_slitPlane_iff_arg.mp (slit x)).1
    refine ⟨⟨by dsimp; linarith [ha.1],by dsimp; linarith⟩,?_⟩
    rw [Circle.exp_add,Circle.exp_arg]
    unfold w
    rw [div_mul_cancel,mul_div_cancel]

private theorem family_correction (hγ : Continuous γ) (inj : Function.Injective γ)
    (hq : Continuous q) (hc : Continuous c) (ne : ∀ x, q x ≠ c x) :
    ∃ b : X → ℝ, Continuous b ∧
      ((∀ x, bearing (γ (c x) - γ (q x)) = q x * Circle.exp (b x)) ∨
       (∀ x, bearing (γ (c x) - γ (q x)) = (q x)⁻¹ * Circle.exp (b x))) := by
  obtain ⟨d,hd,gd⟩ := chord_gap hq hc ne
  let t : X → I := fun x => ⟨d x / (2*π), div_nonneg (gd x).1.1.le two_pi_pos.le,
    (div_le_one two_pi_pos).mpr (gd x).1.2.le⟩
  let f : X → Band := fun x => (t x, q x * Circle.exp (π * (t x).val))
  have ct : Continuous t := (hd.div_const _).subtype_mk _
  have cf : Continuous f := ct.prodMk (hq.mul (Circle.exp.continuous.comp
    (continuous_const.mul (continuous_subtype_val.comp ct))))
  have gapf (x) : gap (f x) = d x := mul_div_cancel₀ _ two_pi_pos.ne'
  have zf (x) : f x ∈ genuine := by
    change 0 < gap (f x) ∧ gap (f x) < 2*π
    rw [gapf]
    exact (gd x).1
  have en (x) : endpoint (f x) = c x := by
    change q x * Circle.exp (π * (t x).val) * Circle.exp (π * (t x).val) = c x
    rw [mul_assoc,← Circle.exp_add,← two_mul,← mul_assoc]
    exact (congrArg (fun u => q x * Circle.exp u) (gapf x)).trans (gd x).2
  have st (x) : start (f x) = q x := by
    have h := start_gap (f x)
    rw [gapf,en,← (gd x).2] at h
    exact mul_right_cancel h
  obtain ⟨m,b,hm,cb,angle,_⟩ := angle_correction hγ inj
  have val (x) : Circle.exp (m * Complex.arg (q x : ℂ)) * Circle.exp (b (f x)) =
      bearing (γ (c x) - γ (q x)) := by
    rw [← Circle.exp_add,angle _ (zf x) _ ((Circle.exp_arg _).trans (st x).symm)]
    exact congrArg bearing (show γ (endpoint (f x)) - γ (start (f x)) = _ by rw [en,st])
  refine ⟨b ∘ f,continuous_iff_continuousOn_univ.mpr (cb.comp cf.continuousOn (fun x _ => zf x)),?_⟩
  rcases hm with rfl|rfl
  · left
    intro x
    simpa using (val x).symm
  · right
    intro x
    simpa [Circle.exp_neg] using (val x).symm

/-- Depth in the direction n. -/
def depth (n : Circle) (z : ℂ) := (z / (n:ℂ)).re

theorem depth_sub (n : Circle) (z w : ℂ) :
    depth n (z-w) = depth n z - depth n w := by
  simp only [depth, sub_div, Complex.sub_re]

theorem depth_cont : Continuous (fun p : Circle × ℂ => depth p.1 p.2) :=
  Complex.continuous_re.comp (continuous_snd.div (continuous_coe continuous_fst)
    (fun p => p.1.coe_ne_zero))

omit [TopologicalSpace X] in
theorem slit_of_face (inj : Function.Injective γ) (ne : ∀ x, q x ≠ c x)
    (face : ∀ x, 0 ≤ depth (n x) (γ (c x) - γ (q x))) :
    ∀ x, (γ (c x) - γ (q x)) / (n x : ℂ) ∈ Complex.slitPlane := by
  intro x
  apply Complex.mem_slitPlane_iff.mpr
  rcases (face x).eq_or_lt with eq|lt
  · exact .inr (fun e => div_ne_zero (sub_ne_zero.mpr (inj.ne (ne x).symm))
      (n x).coe_ne_zero (Complex.ext eq.symm e))
  exact .inl lt

theorem direction_adjustment_slit (hγ : Continuous γ) (inj : Function.Injective γ)
    (hq : Continuous q) (hc : Continuous c) (hn : Continuous n) (ne : ∀ x, q x ≠ c x)
    (slit : ∀ x, (γ (c x) - γ (q x)) / (n x : ℂ) ∈ Complex.slitPlane) :
    ∃ (r : Circle → Circle) (l : X → ℝ), Continuous r ∧ (r = id ∨ r = Inv.inv) ∧
      Continuous l ∧ ∀ x, q x * Circle.exp (l x) = r (n x) := by
  let d := fun x => γ (c x) - γ (q x)
  have nz (x) : d x ≠ 0 := sub_ne_zero.mpr (inj.ne (ne x).symm)
  let v := fun x => d x / (n x : ℂ)
  have cv : Continuous v :=
    ((hγ.comp hc).sub (hγ.comp hq)).div (continuous_coe hn) (fun x => (n x).coe_ne_zero)
  have ca : Continuous (fun x => Complex.arg (v x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (Complex.continuousAt_arg (show v x ∈ Complex.slitPlane from slit x)).comp cv.continuousAt
  have ratio (x) : Circle.exp (Complex.arg (v x)) = bearing (d x) / n x := by
    apply Circle.ext
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz x)))
    have k := Exchange.radial (v x)
    have e : ‖v x‖ = ‖d x‖ := by simp [v,norm_div,Circle.norm_coe]
    rw [e] at k
    rw [Circle.coe_div,← mul_div_assoc,Exchange.radial]
    exact k
  obtain ⟨b,cb,h|h⟩ := family_correction hγ inj hq hc ne
  · refine ⟨id,fun x => b x - Complex.arg (v x),continuous_id,.inl rfl,cb.sub ca,?_⟩
    intro x
    rw [Circle.exp_sub,ratio,mul_div_assoc',← h x,div_div_cancel]
    rfl
  · refine ⟨Inv.inv,fun x => Complex.arg (v x) - b x,continuous_inv,.inr rfl,ca.sub cb,?_⟩
    intro x
    rw [Circle.exp_sub,ratio,h]
    simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]

theorem direction_adjustment (hγ : Continuous γ) (inj : Function.Injective γ)
    (hq : Continuous q) (hc : Continuous c) (hn : Continuous n) (ne : ∀ x, q x ≠ c x)
    (face : ∀ x, 0 ≤ depth (n x) (γ (c x) - γ (q x))) :
    ∃ (r : Circle → Circle) (l : X → ℝ), Continuous r ∧ (r = id ∨ r = Inv.inv) ∧
      Continuous l ∧ ∀ x, q x * Circle.exp (l x) = r (n x) :=
  direction_adjustment_slit hγ inj hq hc hn ne (slit_of_face inj ne face)

/-- The ordered parameters on an indexed half-turn. -/
def halfTest (F : Circle → Circle → Circle) (z : Circle) : Circle :=
  F z (z * Circle.exp π)

/-- Up to a real argument, the test on this family is the test on
a half-turn indexed by the normal or by its inverse. -/
theorem normal_phase_slit (hγ : Continuous γ) (inj : Function.Injective γ)
    (hq : Continuous q) (hc : Continuous c) (hn : Continuous n) (ne : ∀ x, q x ≠ c x)
    (slit : ∀ x, (γ (c x) - γ (q x)) / (n x : ℂ) ∈ Complex.slitPlane)
    {F : Circle → Circle → Circle}
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2}) :
    ∃ (U : Circle → Circle) (b : X → ℝ),
      (U = halfTest F ∨ U = halfTest F ∘ Inv.inv) ∧ Continuous b ∧
      ∀ x, Circle.exp (b x) = U (n x) / F (q x) (c x) := by
  obtain ⟨r,l,_,orientation,cl,last⟩ := direction_adjustment_slit hγ inj hq hc hn ne slit
  obtain ⟨d,cd,op⟩ := chord_gap hq hc ne
  let A : X × I → Circle := fun p => q p.1 * Circle.exp (p.2.val * l p.1)
  let t : X × I → ℝ := fun p => (1-p.2.val)*d p.1 + p.2.val*π
  let B := fun p => A p * Circle.exp (t p)
  have ct : Continuous t := by unfold t; fun_prop
  have ca : Continuous A := by unfold A; fun_prop
  have cb : Continuous B := ca.mul (Circle.exp.continuous.comp ct)
  have neq (p : X × I) : A p ≠ B p := by
    have h : t p ∈ Ioo 0 (2*π) :=
      (convex_Ioo (𝕜 := ℝ) 0 (2*π)) (op p.1).1
        (show π ∈ Ioo 0 (2*π) from ⟨pi_pos,by linarith [pi_pos]⟩)
        (sub_nonneg.mpr p.2.property.2) p.2.property.1 (sub_add_cancel _ _)
    have no : Circle.exp (t p) ≠ 1 := by
      simpa using apart h.1 (by linarith [h.2])
    exact fun e => no (mul_left_cancel (e.symm.trans (mul_one _).symm))
  let H := fun p : X × I => F (A p) (B p)
  have ch : Continuous H := continuous_iff_continuousOn_univ.mpr
    (cf.comp (ca.prodMk cb).continuousOn (fun p _ => neq p))
  obtain ⟨b,hb,eb⟩ := terminal_lift (fun p : X × I => H p / H (p.1,0))
    (ch.div' (ch.comp (continuous_fst.prodMk continuous_const))) (fun x => div_self' _)
  refine ⟨halfTest F ∘ r,b,?_,hb,fun x => ?_⟩
  · rcases orientation with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · have a : A (x,1) = r (n x) := by simpa [A] using last x
    have g : A (x,0) = q x := by simp [A]
    simpa [H,B,a,g,t,(op x).2,halfTest] using eb x

theorem normal_phase (hγ : Continuous γ) (inj : Function.Injective γ)
    (hq : Continuous q) (hc : Continuous c) (hn : Continuous n) (ne : ∀ x, q x ≠ c x)
    (face : ∀ x, 0 ≤ depth (n x) (γ (c x) - γ (q x)))
    {F : Circle → Circle → Circle}
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2}) :
    ∃ (U : Circle → Circle) (b : X → ℝ),
      (U = halfTest F ∨ U = halfTest F ∘ Inv.inv) ∧ Continuous b ∧
      ∀ x, Circle.exp (b x) = U (n x) / F (q x) (c x) :=
  normal_phase_slit hγ inj hq hc hn ne (slit_of_face inj ne face) cf

end SquarePeg.Support
