import SquarePeg.SupportSweep

/-! A half-turn obstruction for phases of odd degree. -/
noncomputable section
namespace SquarePeg.Support
open Real Exchange RelativePhase

def OddDegree (U : Circle → Circle) : Prop :=
  ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, Circle.exp (b t) = U (Circle.exp t)) ∧
    ∀ t, Circle.exp ((b (t+2*π) - b t)/2) = antipode 1

variable {U : Circle → Circle}

private theorem halfExp (t : ℝ) : Circle.exp (t + π) = antipode (Circle.exp t) := by
  have h : (Circle.exp π : ℂ) = -1 := by
    apply (sq_eq_one_iff.mp (show (Circle.exp π : ℂ)^2 = 1 by
      rw [sq,← Circle.coe_mul,← Circle.exp_add,← two_mul,Circle.exp_two_pi,Circle.coe_one])).resolve_left
    exact fun e => Circle.exp_pi_ne_one (Circle.ext e)
  apply Circle.ext
  rw [Circle.exp_add,Circle.coe_mul,h,antipode_val,mul_neg_one]

private theorem antiInv : (antipode 1)⁻¹ = antipode 1 := by
  apply inv_eq_of_mul_eq_one_right
  apply Circle.ext
  simp

theorem OddDegree.inv (h : OddDegree U) : OddDegree (U ∘ Inv.inv) := by
  obtain ⟨b,cb,eb,odd⟩ := h
  refine ⟨fun t => b (-t),cb.comp continuous_id.neg,fun t => ?_,fun t => ?_⟩
  · rw [eb,Circle.exp_neg]; rfl
  · have e := odd (-(t+2*π))
    rw [show -(t+2*π)+2*π = -t by ring] at e
    rw [show (b (-(t+2*π)) - b (-t))/2 = -((b (-t) - b (-(t+2*π)))/2) by ring,
      Circle.exp_neg,e,antiInv]

/-- A reciprocal square root of the half-turn quotient would become
constant after a half-angle correction, yet negate after a half-turn. -/
theorem OddDegree.obstruction (h : OddDegree U) :
    ¬ ∃ v : Circle → Circle, Continuous v ∧
      (∀ n, v n * v n = U n / U (antipode n)) ∧
      ∀ n, v (antipode n) = (v n)⁻¹ := by
  obtain ⟨b,cb,eb,odd⟩ := h
  rintro ⟨v,cv,vv,op⟩
  let w := fun t => v (Circle.exp t) * Circle.exp ((b (t+π) - b t)/2)
  have cw : Continuous w := (cv.comp Circle.exp.continuous).mul
    (Circle.exp.continuous.comp (((cb.comp (continuous_id.add continuous_const)).sub cb).div_const 2))
  have sqw (t) : w t * w t = 1 := by
    unfold w
    rw [mul_mul_mul_comm,vv,← Circle.exp_add,add_halves,Circle.exp_sub,eb,eb,halfExp,
      div_mul_div_cancel,div_self']
  let z := fun t => ((w t / w 0 : Circle) : ℂ)
  have cz : Continuous z := continuous_subtype_val.comp (cw.div' continuous_const)
  have sqz (t) : z t ^ 2 = 1 := by
    unfold z
    rw [sq,← Circle.coe_mul,div_mul_div_comm,sqw,sqw,div_self',Circle.coe_one]
  have cl : IsClopen {t | z t = 1} := by
    refine ⟨isClosed_eq cz continuous_const,isClosed_compl_iff.mp ?_⟩
    rw [show {t | z t = 1}ᶜ = {t | z t = -1} by
      ext t
      change z t ≠ 1 ↔ z t = -1
      exact ⟨fun e => (sq_eq_one_iff.mp (sqz t)).resolve_left e,fun e => by rw [e]; norm_num⟩]
    exact isClosed_eq cz continuous_const
  have same : w (0+π) = w 0 := by
    apply div_eq_one.mp
    apply Circle.ext
    rw [Circle.coe_one]
    change 0+π ∈ {t | z t = 1}
    rw [cl.eq_univ ⟨0,by simp [z]⟩]
    exact Set.mem_univ _
  have flip (t : ℝ) : w t * w (t+π) = antipode 1 := by
    unfold w
    rw [mul_mul_mul_comm,halfExp t,op,mul_inv_cancel,one_mul,← Circle.exp_add,
      show t+π+π=t+2*π by ring,
      show (b (t+π)-b t)/2 + (b (t+2*π)-b (t+π))/2 = (b (t+2*π)-b t)/2 by ring,odd]
  have bad := flip 0
  rw [same,sqw] at bad
  have eq := congrArg (fun u : Circle => (u:ℂ)) bad
  norm_num at eq

theorem OddDegree.essential (h : OddDegree U) : Essential ∅ U := by
  rintro ⟨l,cl,el,_⟩
  have ca : Continuous antipode := by
    apply (continuous_induced_rng (f := fun z : Circle => (z : ℂ)) (g := antipode)).2
    exact (continuous_coe (q := id) continuous_id).neg
  apply h.obstruction
  refine ⟨fun n => Circle.exp ((l n - l (antipode n))/2),
    Circle.exp.continuous.comp ((cl.sub (cl.comp ca)).div_const 2),fun n => ?_,fun n => ?_⟩
  · rw [← Circle.exp_add,add_halves,Circle.exp_sub,el,el]
  · dsimp only
    rw [show antipode (antipode n) = n from Circle.ext (neg_neg (n:ℂ)),
      show (l (antipode n) - l n)/2 = -((l n-l (antipode n))/2) by ring,Circle.exp_neg]

end SquarePeg.Support
