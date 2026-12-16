import SquarePeg.OppositePivots
import SquarePeg.SupportOdd
import SquarePeg.SupportContacts

/-!
# Opposite parities on the same support gap

Changing a normal to its antipode and exchanging the endpoints
leaves the support data intact. The half-angle of the difference
of the lifted phases detects an odd jump of exactly one of the two
ordered tests. No one-sided choice of support points is necessary.
-/

noncomputable section
namespace SquarePeg.Support
open Set Exchange
open scoped unitInterval

variable {γ : Circle → ℂ} {F : Circle → Circle → Circle}
  {f : I → Position} {x y : I}

theorem Gap.flipped (g : Gap γ f x y) : Gap γ (flip ∘ f) x y := by
  obtain ⟨cf,fi,ok,hn,fix⟩ := g.motion
  refine ⟨⟨flip_cont.comp cf,flip_involutive.injective.comp fi,
    fun t => flip_allowed (ok t),fun t => congrArg antipode (hn t),
    fix.symm⟩,g.lt,flip_pivot g.left,flip_pivot g.right,?_⟩
  intro t ht h
  exact g.between t ht (by simpa using flip_pivot h)

/-- The sign computed by lifting the argument on a closed gap and
removing the canonical argument of each endpoint. -/
def Jump (g : I → Circle) (x y : I) (a : Circle) : Prop :=
  ∃ l : I → ℝ, ContinuousOn l (Icc x y) ∧
    (∀ t ∈ Icc x y, Circle.exp (l t) = g t) ∧
    Circle.exp (((l y - cut 0 (g y)) - (l x - cut 0 (g x)))/2) = a

theorem Jump.changes {g : I → Circle} {a} (h : Jump g x y a) (ne : a ≠ 1) :
    Changes g x y := by
  obtain ⟨l,cl,el,endpoints⟩ := h
  exact ⟨l,cl,el,fun e => ne (by rw [← endpoints,e,sub_self,zero_div,Circle.exp_zero])⟩

private theorem gap_jump {U : Circle → Circle} {b : Position → ℝ}
    (cb : ContinuousOn b (Allowed γ))
    (eb : ∀ p ∈ Allowed γ, Circle.exp (b p) = U p.1 / readPhase F p)
    (g : Gap γ f x y) :
    Jump (readPhase F ∘ f) x y
      (Circle.exp (((b (f x) + cut 0 (readPhase F (f x))) -
        (b (f y) + cut 0 (readPhase F (f y))))/2)) := by
  let a := Complex.arg (U (f 0).1 : ℂ)
  refine ⟨fun t => a - b (f t),continuousOn_const.sub
    (cb.comp g.motion.1.continuousOn (fun t _ => g.motion.2.2.1 t)),fun t _ => ?_,?_⟩
  · rw [Circle.exp_sub,eb _ (g.motion.2.2.1 t),g.motion.2.2.2.1,Circle.exp_arg,div_div_cancel]
    rfl
  · simp only [Function.comp_apply]
    congr 1
    ring

private theorem jump_sign {g : I → Circle} {a : Circle} (le : x ≤ y)
    (h : Jump g x y a) : a = 1 ∨ a = antipode 1 := by
  obtain ⟨l,_,el,rfl⟩ := h
  have sign (z : Circle) (e : z*z = 1) : z = 1 ∨ z = antipode 1 := by
    have sq : (z:ℂ)^2 = 1 := by rw [sq,← Circle.coe_mul,e,Circle.coe_one]
    rcases sq_eq_one_iff.mp sq with p|p
    · exact .inl (Circle.ext p)
    · exact .inr (Circle.ext p)
  apply sign
  rw [← Circle.exp_add,add_halves,Circle.exp_sub,Circle.exp_sub,Circle.exp_sub,
    exp_cut,exp_cut,el _ (left_mem_Icc.mpr le),el _ (right_mem_Icc.mpr le)]
  simp

private theorem paired_selection (hγ : Continuous γ) (inj : Function.Injective γ)
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2})
    (odd : OddDegree (halfTest F))
    (avoid : ∀ p ∈ Pivots γ, readPhase F p ≠ 1) :
    ∃ (f : I → Position) (x y : I) (a b : Circle), Gap γ f x y ∧
      Jump (readPhase F ∘ f) x y a ∧ Jump (readPhase F ∘ flip ∘ f) x y b ∧ a ≠ b := by
  obtain ⟨U,b,orientation,cb,eb⟩ := lift_on_allowed hγ inj cf
  have oddU : OddDegree U := by
    rcases orientation with rfl|rfl
    · exact odd
    · exact odd.inv
  let L := fun p => b p + cut 0 (readPhase F p)
  have sub := pivot_allowed hγ inj
  have zc : ContinuousOn (readPhase F) (Allowed γ) :=
    cf.comp continuous_snd.continuousOn (fun _ h => h.1)
  have cl : ContinuousOn L (Pivots γ) := (cb.mono sub).add
    (cut_cont continuousOn_const (zc.mono sub) (fun p hp => by simpa using avoid _ hp))
  have el (p) (hp : p ∈ Pivots γ) : Circle.exp (L p) = U p.1 := by
    rw [show L p = _ from rfl,Circle.exp_add,eb p (sub hp),exp_cut,div_mul_cancel]
  obtain ⟨p,hp,r,hr,hn,fix,diff⟩ := paired_pivots hγ oddU.obstruction cl el
  obtain ⟨f,hf,zero,one⟩ := move_support hγ inj hp hr hn fix
    (fun e => diff (by rw [e]))
  let T := f ⁻¹' Pivots γ
  let v := fun t => Circle.exp ((L (f t) - L (flip (f t)))/2)
  have kt : IsClosed T := (compact_pivots hγ).isClosed.preimage hf.1
  have cv : ContinuousOn v T :=
    Circle.exp.continuous.comp_continuousOn (((cl.comp hf.1.continuousOn (fun _ h => h)).sub
      (cl.comp (flip_cont.comp hf.1).continuousOn (fun _ h => flip_pivot h))).div_const 2)
  have eq (t) (h : t ∈ T) : v t * v t = U (f 0).1 / U (antipode (f 0).1) := by
    unfold v
    rw [← Circle.exp_add,add_halves,Circle.exp_sub,el _ h,el _ (flip_pivot h)]
    change U (f t).1 / U (antipode (f t).1) = _
    rw [hf.2.2.2.1]
  have z : (0:I) ∈ T := show f 0 ∈ Pivots γ from zero.symm ▸ hp
  have o : (1:I) ∈ T := show f 1 ∈ Pivots γ from one.symm ▸ hr
  obtain ⟨x,hx,y,hy,lt,openGap,jump⟩ := paired_gap kt z o cv eq
    (by simpa only [v,zero,one] using diff)
  have g : Gap γ f x y := ⟨hf,lt,hx,hy,openGap⟩
  refine ⟨f,x,y,_,_,g,gap_jump cb eb g,gap_jump cb eb g.flipped,?_⟩
  change Circle.exp ((L (f x) - L (f y))/2) ≠
    Circle.exp ((L (flip (f x)) - L (flip (f y)))/2)
  intro h
  apply jump
  apply div_eq_one.mp
  unfold v
  rw [← Circle.exp_sub,show (L (f x) - L (flip (f x)))/2 - (L (f y) - L (flip (f y)))/2 =
    (L (f x) - L (f y))/2 - (L (flip (f x)) - L (flip (f y)))/2 by ring,
    Circle.exp_sub,h,div_self']

theorem paired_sweep (hγ : Continuous γ) (inj : Function.Injective γ)
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2})
    (odd : OddDegree (halfTest F)) (avoid : ∀ p ∈ Pivots γ, readPhase F p ≠ 1) :
    ∃ (f : I → Position) (x y : I), Gap γ f x y ∧
      Jump (readPhase F ∘ f) x y (antipode 1) ∧ Jump (readPhase F ∘ flip ∘ f) x y 1 := by
  obtain ⟨f,x,y,a,b,g,h,k,diff⟩ := paired_selection hγ inj cf odd avoid
  rcases jump_sign g.lt.le h with rfl|rfl <;> rcases jump_sign g.lt.le k with rfl|rfl
  · exact (diff rfl).elim
  · refine ⟨flip ∘ f,x,y,g.flipped,k,?_⟩
    simpa only [Function.comp_def,flip_flip] using h
  · exact ⟨f,x,y,g,h,k⟩
  · exact (diff rfl).elim


theorem Jump.unique {g : I → Circle} {a b : Circle}
    (le : x ≤ y) (ha : Jump g x y a) (hb : Jump g x y b) : a = b := by
  obtain ⟨u,cu,eu,rfl⟩ := ha
  obtain ⟨v,cv,ev,rfl⟩ := hb
  have eq (t) (ht : t ∈ Icc x y) : Circle.exp (u t - v t) = 1 := by
    rw [Circle.exp_sub,eu t ht,ev t ht,div_self']
  have e : u x - v x = u y - v y := constant_exp isPreconnected_Icc (cu.sub cv) eq
    (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  congr 1
  linarith

/-- Exactly one parity is odd on this gap, and both inside-contact
roles occur there for the odd orientation. -/
theorem Defining.paired_contacts {ρ : ℂ → ℝ} (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ))
    (odd : OddDegree (halfTest (phase γ ρ))) :
    ∃ (f : I → Position) (x y : I), Gap γ f x y ∧
      Jump (readPhase (phase γ ρ) ∘ f) x y (antipode 1) ∧
      Jump (readPhase (phase γ ρ) ∘ flip ∘ f) x y 1 ∧
      Changes (readPhase (phase γ ρ) ∘ f) x y ∧ InsideRoles γ ρ f x y := by
  obtain ⟨f,x,y,g,h,k⟩ := paired_sweep hγ inj (d.phase_cont hγ inj miss) odd
    (fun p hp => by simpa using d.avoid miss hγ inj hp 0 ⟨le_rfl,by positivity⟩)
  have neg : antipode 1 ≠ 1 := by
    intro e
    have eq := congrArg (fun z : Circle => (z : ℂ)) e
    norm_num at eq
  exact ⟨f,x,y,g,h,k,h.changes neg,g.inside d hγ inj miss (h.changes neg)⟩

end SquarePeg.Support
