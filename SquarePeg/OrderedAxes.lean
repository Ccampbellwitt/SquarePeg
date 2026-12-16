import SquarePeg.RootProjection
import SquarePeg.StripLift

/-! Two successive axis crossings of one continuous family. -/
namespace SquarePeg.ExtraCircle
open Set Real AlignedIncidence
open scoped unitInterval

variable {T : Type*} [MetricSpace T] [CompactSpace T] [ConnectedSpace T]

private theorem levels (l : T × I → ℝ) (cl : Continuous l) (a b : ℝ) (ab : a < b)
    (h0 : ∀ x, l (x,0) < a) (h1 : ∀ x, b < l (x,1)) :
    ∃ S : Set (T × I × I), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = Set.univ ∧
      (∀ p ∈ S, 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1) ∧
      ∀ p ∈ S, l (p.1,p.2.1) = a ∧ l (p.1,p.2.2) = b := by
  obtain ⟨A,ka,ca,ea,pa⟩ := Exchange.continuum_projection (fun p => l p - a)
    (cl.sub continuous_const) 0 1 (fun x => sub_neg.mpr (h0 x))
    (fun x => sub_pos.mpr (ab.trans (h1 x)))
  letI : ConnectedSpace A := isConnected_iff_connectedSpace.mp ca
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ka
  let D : A × I → T × I := fun p => (p.1.val.1, max p.1.val.2 p.2)
  have cd : Continuous D := by unfold D; fun_prop
  have ha (x : A) : l x.val = a := sub_eq_zero.mp (ea _ x.property)
  obtain ⟨B,kb,cb,eb,pb⟩ := Exchange.continuum_projection (fun p => l (D p) - b)
    ((cl.comp cd).sub continuous_const) 0 1 (by
      intro x
      apply sub_neg.mpr
      simpa [D, max_eq_left (show (0:I) ≤ x.val.2 from bot_le)] using (ha x).trans_lt ab)
    (by
      intro x
      apply sub_pos.mpr
      simpa [D, max_eq_right (show x.val.2 ≤ (1:I) from le_top)] using h1 x.val.1)
  let E : A × I → T × I × I := fun p => (p.1.val.1,p.1.val.2,p.2)
  have ce : Continuous E := by unfold E; fun_prop
  have spec (p : A × I) (hp : p ∈ B) :
      p.1.val.2 < p.2 ∧ l (p.1.val.1,p.2) = b := by
    have e : l (p.1.val.1, max p.1.val.2 p.2) = b := sub_eq_zero.mp (eb p hp)
    have h : p.1.val.2 < p.2 := by
      by_contra! hh
      rw [max_eq_left hh] at e
      exact ab.ne ((ha p.1).symm.trans e)
    rw [max_eq_right h.le] at e
    exact ⟨h,e⟩
  refine ⟨E '' B, kb.image ce, cb.image E ce.continuousOn, eq_univ_of_forall ?_, ?_, ?_⟩
  · intro x
    obtain ⟨u,hu⟩ := pa x
    obtain ⟨v,hv⟩ := pb ⟨(x,u),hu⟩
    exact ⟨_,⟨_,hv,rfl⟩,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨hu,hv⟩ := spec p hp
    refine ⟨lt_of_le_of_ne bot_le ?_,hu,lt_of_le_of_ne le_top ?_⟩
    · intro e
      have eq := h0 p.1.val.1
      change (0:I) = p.1.val.2 at e
      rw [e] at eq
      exact eq.ne (ha p.1)
    · intro e
      change p.2 = 1 at e
      rw [e] at hv
      exact (h1 _).ne hv.symm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨ha p.1,(spec p hp).2⟩

omit [CompactSpace T] [ConnectedSpace T] in
private theorem angle (z : T × I → ℂ) (cz : Continuous z) (nz : ∀ p, z p ≠ 0)
    (st : ∀ x, (z (x,0)).re < 0 ∧ 0 < (z (x,0)).im) :
    ∃ l : T × I → ℝ, Continuous l ∧ (∀ x, π/2 < l (x,0) ∧ l (x,0) < π) ∧
    ∀ p, (z p).re = ‖z p‖ * cos (l p) ∧ (z p).im = ‖z p‖ * sin (l p) := by
  let F := fun p => bearing (z p)
  have cf := continuous_bearing cz nz
  let H := fun p : (T × I) × I => F (p.1.1, min p.1.2 p.2) / F (p.1.1,0)
  have ch : Continuous H := (cf.comp (continuous_fst.fst.prodMk
    (continuous_fst.snd.min continuous_snd))).div' (cf.comp
    (continuous_fst.fst.prodMk continuous_const))
  obtain ⟨g,cg,eg⟩ := ChordAngle.terminal_lift H ch (fun p => by
    simp [H,min_eq_right (show (0:I) ≤ p.2 from bot_le)])
  have eg' (p : T × I) : Circle.exp (g p) = F p / F (p.1,0) := by
    simpa [H,min_eq_left (show p.2 ≤ (1:I) from le_top)] using eg p
  let l := fun p : T × I => g p - g (p.1,0) + Complex.arg (z (p.1,0))
  have ca : Continuous (fun p : T × I => Complex.arg (z (p.1,0))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ContinuousAt.comp' (f := fun q : T × I => z (q.1,0))
      (Complex.continuousAt_arg (show z (p.1,0) ∈ Complex.slitPlane from Or.inr (st p.1).2.ne'))
      (cz.comp (continuous_fst.prodMk continuous_const)).continuousAt
  refine ⟨l,(cg.sub (cg.comp (continuous_fst.prodMk continuous_const))).add ca,?_,?_⟩
  · intro x
    simp only [l,sub_self,zero_add]
    exact ⟨lt_of_not_ge fun e => (Complex.arg_le_pi_div_two_iff.mp e).elim
      (not_le.mpr (st x).1) (not_lt.mpr (st x).2.le),
      Complex.arg_lt_pi_iff.mpr (.inr (st x).2.ne')⟩
  · intro p
    have e : Circle.exp (l p) = F p := by
      rw [show l p = _ from rfl, Circle.exp_add,Circle.exp_sub,eg',eg']
      change _ / (_ / _) * F (p.1,0) = _
      rw [div_self',div_one,div_mul_cancel]
    have r : (‖z p‖ : ℂ) * (Circle.exp (l p) : ℂ) = z p := by
      rw [e]
      exact Complex.norm_mul_exp_arg_mul_I (z p)
    rw [Circle.coe_exp] at r
    exact ⟨by simpa using (congrArg Complex.re r).symm,
      by simpa using (congrArg Complex.im r).symm⟩


/-- The two coordinate crossings can be taken in order over the whole
base, in one common pair of open half-axes. -/
theorem ordered_axes {f g : T × I → ℝ} (cf : Continuous f) (cg : Continuous g)
    (start : ∀ x, f (x,0) < 0 ∧ 0 < g (x,0))
    (finish : ∀ x, 0 < f (x,1) ∧ g (x,1) < 0)
    (nz : ∀ p, f p ≠ 0 ∨ g p ≠ 0) :
    ∃ S : Set (T × I × I), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = Set.univ ∧
      (∀ p ∈ S, 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1) ∧
      ((∀ p ∈ S, g (p.1,p.2.1) = 0 ∧ f (p.1,p.2.1) < 0 ∧
        f (p.1,p.2.2) = 0 ∧ g (p.1,p.2.2) < 0) ∨
       (∀ p ∈ S, f (p.1,p.2.1) = 0 ∧ 0 < g (p.1,p.2.1) ∧
        g (p.1,p.2.2) = 0 ∧ 0 < f (p.1,p.2.2))) := by
  let z := fun p => (f p : ℂ) + (g p : ℂ) * Complex.I
  have cz : Continuous z := by unfold z; fun_prop
  have n (p) : z p ≠ 0 := by
    intro e
    exact (nz p).elim (fun h => h (by simpa [z] using congrArg Complex.re e))
      (fun h => h (by simpa [z] using congrArg Complex.im e))
  obtain ⟨l,cl,sl,el⟩ := angle z cz n (by simpa [z] using start)
  have e (p) : f p = ‖z p‖ * cos (l p) ∧ g p = ‖z p‖ * sin (l p) := by
    simpa only [z,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add] using el p
  have np (p) := norm_pos_iff.mpr (n p)
  have dich (x) : l (x,1) < 0 ∨ π + π/2 < l (x,1) := by
    by_contra! h
    obtain ⟨a,b⟩ := finish x
    rw [(e _).1] at a
    rw [(e _).2] at b
    rcases le_total (l (x,1)) π with lt|gt
    · exact not_le.mpr b (mul_nonneg (norm_nonneg _) (sin_nonneg_of_nonneg_of_le_pi h.1 lt))
    · exact not_le.mpr a (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
        (cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos]) h.2))
  by_cases pos : ∀ x, π + π/2 < l (x,1)
  · obtain ⟨S,k,c,p,o,h⟩ := levels l cl π (π+π/2) (by linarith [pi_pos])
      (fun x => (sl x).2) pos
    refine ⟨S,k,c,p,o,Or.inl ?_⟩
    intro q hq
    obtain ⟨a,b⟩ := h q hq
    rw [(e _).2,(e _).1,(e (q.1,q.2.2)).1,(e (q.1,q.2.2)).2,a,b]
    simp [cos_add,sin_add,np]
  · push_neg at pos
    obtain ⟨x,hx⟩ := pos
    have neg (y) : l (y,1) < 0 := by
      by_contra! hy
      obtain ⟨w,_,hw⟩ := isPreconnected_univ.intermediate_value (mem_univ x)
        (mem_univ y) (cl.comp (continuous_id.prodMk continuous_const)).continuousOn
        (show (0:ℝ) ∈ Icc (l (x,1)) (l (y,1)) from
          ⟨((dich x).resolve_right (not_lt.mpr hx)).le,hy⟩)
      change l (w,1) = 0 at hw
      rcases dich w with t|t <;> linarith [pi_pos]
    obtain ⟨S,k,c,p,o,h⟩ := levels (fun p => -l p) cl.neg (-(π/2)) 0
      (by linarith [pi_pos]) (fun y => neg_lt_neg (sl y).1)
      (fun y => neg_pos.mpr (neg y))
    refine ⟨S,k,c,p,o,Or.inr ?_⟩
    intro q hq
    obtain ⟨a,b⟩ := h q hq
    rw [(e _).1,(e _).2,(e (q.1,q.2.2)).2,(e (q.1,q.2.2)).1,neg_inj.mp a,neg_eq_zero.mp b]
    simp [np]

end SquarePeg.ExtraCircle
