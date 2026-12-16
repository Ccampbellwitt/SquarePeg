import SquarePeg.StripLift

/-!
# Crossing a connected barrier in the closed right half-plane

The barrier needs no paths. The two tangent contacts detect incompatible
lifts of the bearing from a moving point if the moving point avoids it.
-/

noncomputable section

namespace SquarePeg.HalfPlaneCrossing

open Real AlignedIncidence
open scoped unitInterval

private theorem right_arg {Y : Type*} [TopologicalSpace Y] {v : Y → ℂ}
    (hc : Continuous v) (hn : ∀ y, v y ≠ 0) (hr : ∀ y, 0 ≤ (v y).re) :
    Continuous (fun y => Complex.arg (v y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply ContinuousAt.comp' _ hc.continuousAt
  apply Complex.continuousAt_arg
  apply Complex.mem_slitPlane_iff.mpr
  rcases (hr y).eq_or_lt with e|h
  · exact .inr (fun k => hn y (Complex.ext e.symm k))
  · exact .inl h

private theorem left_shift {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {v : Y → ℂ} {a : Y → ℝ} (hc : Continuous v) (hn : ∀ y, v y ≠ 0)
    (hr : ∀ y, (v y).re ≤ 0) (ha : Continuous a)
    (he : ∀ y, Circle.exp (a y) = bearing (v y)) (p q : Y) :
    a p - Complex.arg (-v p) = a q - Complex.arg (-v q) := by
  let d := fun y => a y - Complex.arg (-v y)
  have hd : Continuous d := ha.sub (right_arg hc.neg (fun y => neg_ne_zero.mpr (hn y))
    (fun y => neg_nonneg.mpr (hr y)))
  have e (y) : Circle.exp (d y) = Circle.exp π := by
    rw [show d y = _ from rfl, Circle.exp_sub,he,div_eq_iff_eq_mul]
    apply Circle.ext
    rw [Circle.coe_mul,Circle.coe_exp π,Complex.exp_pi_mul_I,neg_one_mul]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn y)))
    rw [Exchange.radial,mul_neg]
    change v y = -(↑‖v y‖ * (bearing (-v y) : ℂ))
    rw [← norm_neg (v y),Exchange.radial,neg_neg]
  have h : d = fun _ => d q := by
    apply (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
      isLocalHomeomorph_circleExp.isLocallyInjective hd continuous_const _ q rfl
    exact funext fun y => (e y).trans (e q).symm
  exact congrFun h p

/-- A moving test whose two distinguished side edges and final face lie
in the closed left half-plane. Its initial face lies on the right,
with opposite imaginary signs at the distinguished points. -/
theorem moving_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {v : X × I → ℂ} (cv : Continuous v)
    (start : ∀ x, 0 ≤ (v (x,0)).re) (finish : ∀ x, (v (x,1)).re ≤ 0)
    {a b : X} (ar : ∀ t, (v (a,t)).re ≤ 0) (ai : 0 < (v (a,0)).im)
    (br : ∀ t, (v (b,t)).re ≤ 0) (bi : (v (b,0)).im < 0) :
    ∃ x t, v (x,t) = 0 := by
  by_contra! miss
  have nv : ∀ p, v p ≠ 0 := fun p => miss p.1 p.2
  let P := fun x => v (x,0)
  have hp : Continuous P := cv.comp (continuous_id.prodMk continuous_const)
  have pn : ∀ x, P x ≠ 0 := fun x => miss x 0
  let f := fun p : (X × I) × I => bearing (v (p.1.1,min p.1.2 p.2)) / bearing (P p.1.1)
  have cf : Continuous f :=
    (continuous_bearing (cv.comp (show Continuous
      (fun p : (X × I) × I => (p.1.1,min p.1.2 p.2)) by fun_prop))
      (fun p => nv _)).div' (continuous_bearing (hp.comp (continuous_fst.comp continuous_fst))
        (fun p => pn _))
  obtain ⟨l,cl,el⟩ := ChordAngle.terminal_lift f cf (by
    intro p
    simp [f,P,min_eq_right (show (0:I) ≤ p.2 from bot_le)])
  have ee (p : X × I) : Circle.exp (l p) = bearing (v p) / bearing (P p.1) := by
    simpa [f,min_eq_left (show p.2 ≤ (1:I) from le_top)] using el p
  let A := fun p : X × I => l p - l (p.1,0) + Complex.arg (P p.1)
  have ca : Continuous A :=
    (cl.sub (cl.comp (continuous_fst.prodMk continuous_const))).add
      ((right_arg hp pn start).comp continuous_fst)
  have ea (p) : Circle.exp (A p) = bearing (v p) := by
    simp only [A,Circle.exp_add,Circle.exp_sub,ee]
    change bearing (v p) / bearing (P p.1) / (bearing (P p.1) /
      bearing (P p.1)) * bearing (P p.1) = _
    rw [div_self',div_one,mul_comm,mul_div_cancel]
  let d := fun p => A p - Complex.arg (-v p)
  have side (x) (hx : ∀ t, (v (x,t)).re ≤ 0) :
      d (x,1) = Complex.arg (P x) - Complex.arg (-P x) := by
    let i := fun t : I => (x,t)
    have ci : Continuous i := continuous_const.prodMk continuous_id
    have h := left_shift (cv.comp ci) (fun t => nv (i t))
      hx
      (ca.comp ci) (fun t => ea (i t)) 1 0
    change d (x,1) = d (x,0) at h
    rw [h]
    simp [d,A,P]
  let i := fun x : X => (x,(1:I))
  have ci : Continuous i := continuous_id.prodMk continuous_const
  have h : d (a,1) = d (b,1) := left_shift (cv.comp ci) (fun x => nv (i x))
    finish (ca.comp ci) (fun x => ea (i x)) a b
  change 0 < (P a).im at ai
  change (P b).im < 0 at bi
  rw [side a ar,side b br,Complex.arg_neg_eq_arg_sub_pi_of_im_pos ai,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg bi] at h
  linarith [pi_pos]

/-- Any right-half-plane path from zero past every point of the barrier meets it.
Only preconnectedness of the parameter space is needed. -/
theorem crossing {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {P : X → ℂ} (hp : Continuous P) (pr : ∀ x, 0 ≤ (P x).re)
    {a b : X} (ar : (P a).re = 0) (ai : 0 < (P a).im)
    (br : (P b).re = 0) (bi : (P b).im < 0)
    {g : I → ℂ} (hg : Continuous g) (gr : ∀ t, 0 ≤ (g t).re)
    (start : g 0 = 0) (finish : ∀ x, (P x).re < (g 1).re) :
    ∃ x t, P x = g t := by
  let v := fun p : X × I => P p.1 - g p.2
  have cv : Continuous v := (hp.comp continuous_fst).sub (hg.comp continuous_snd)
  obtain ⟨x,t,h⟩ := moving_zero cv
    (fun x => by simpa [v,start] using pr x)
    (fun x => sub_nonpos.mpr (finish x).le)
    (a := a) (b := b)
    (fun t => sub_nonpos.mpr (ar.trans_le (gr t)))
    (by simpa [v,start] using ai)
    (fun t => sub_nonpos.mpr (br.trans_le (gr t)))
    (by simpa [v,start] using bi)
  exact ⟨x,t,sub_eq_zero.mp h⟩

/-- In coordinates with support at zero, a continuously prescribed
positive ratio gives opposite collinear contacts with the chosen arc. -/
theorem ratio_contact {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {P : X → ℂ} (hp : Continuous P) (pr : ∀ x, 0 ≤ (P x).re) (pn : ∀ x, P x ≠ 0)
    {a b : X} (ar : (P a).re = 0) (ai : 0 < (P a).im)
    (br : (P b).re = 0) (bi : (P b).im < 0)
    {r : X → ℝ} (hr : Continuous r) (pos : ∀ x, 0 < r x)
    {γ : I → ℂ} (hc : Continuous γ) (left : ∀ t, (γ t).re ≤ 0)
    (start : γ 0 = 0) (finish : ∀ x, (P x).re < -r x * (γ 1).re) :
    ∃ x t, γ t ≠ 0 ∧ P x = (-r x : ℝ) • γ t := by
  let v := fun p : X × I => P p.1 - (-r p.1 : ℝ) • γ p.2
  have cv : Continuous v := (hp.comp continuous_fst).sub
    ((hr.comp continuous_fst).neg.smul (hc.comp continuous_snd))
  have side (x) (hx : (P x).re = 0) (t : I) : (v (x,t)).re ≤ 0 := by
    simp only [v,Complex.sub_re,hx,Complex.smul_re,smul_eq_mul]
    exact sub_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (pos x).le) (left t))
  obtain ⟨x,t,h⟩ := moving_zero cv
    (fun x => by simpa [v,start] using pr x)
    (fun x => by simpa only [v,Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_nonpos]
      using (finish x).le)
    (side a ar) (by simpa [v,start] using ai)
    (side b br) (by simpa [v,start] using bi)
  have eq : P x = (-r x : ℝ) • γ t := sub_eq_zero.mp h
  exact ⟨x,t,fun e => pn x (by simpa [e] using eq),eq⟩

end SquarePeg.HalfPlaneCrossing
