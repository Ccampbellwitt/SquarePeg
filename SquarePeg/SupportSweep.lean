import SquarePeg.SupportMotion

/-!
# A quarter-turn of tests in one support gap

A nonliftable test on the ordered chord cylinder which misses a
closed quadrant at antipodal supports must sweep that quadrant
while one mark remains fixed. The moving endpoint stays on one
open arc between consecutive support contacts. The real lift
change is measured against the cut along the positive real axis.
-/

noncomputable section
namespace SquarePeg.Support
open Set Real RelativePhase
open scoped unitInterval

def readPhase (F : Circle → Circle → Circle) (p : Position) := F p.2.1 p.2.2

variable {γ : Circle → ℂ} {F : Circle → Circle → Circle}

theorem lift_on_allowed (hγ : Continuous γ) (inj : Function.Injective γ)
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2}) :
    ∃ (U : Circle → Circle) (b : Position → ℝ),
      (U = halfTest F ∨ U = halfTest F ∘ Inv.inv) ∧ ContinuousOn b (Allowed γ) ∧
      ∀ p ∈ Allowed γ, Circle.exp (b p) = U p.1 / readPhase F p := by
  classical
  let n : Allowed γ → Circle := fun p => p.val.1
  let q : Allowed γ → Circle := fun p => p.val.2.1
  let c : Allowed γ → Circle := fun p => p.val.2.2
  obtain ⟨U,l,eu,cl,eq⟩ := normal_phase hγ inj (q := q) (c := c) (n := n)
    (by unfold q; fun_prop) (by unfold c; fun_prop) (by unfold n; fun_prop)
    (fun p => p.property.1) (fun p => p.property.2) cf
  let b := fun p : Position => if h : p ∈ Allowed γ then l ⟨p,h⟩ else 0
  refine ⟨U,b,eu,continuousOn_iff_continuous_restrict.mpr ?_,fun p hp => ?_⟩
  · have e : (Allowed γ).restrict b = l := by funext p; simp [b,p.property]
    rw [e]
    exact cl
  · rw [show b p = l ⟨p,hp⟩ by simp [b,hp]]
    exact eq ⟨p,hp⟩

structure Gap (γ : Circle → ℂ) (f : I → Position) (x y : I) : Prop where
  motion : Motion γ f
  lt : x < y
  left : f x ∈ Pivots γ
  right : f y ∈ Pivots γ
  between : ∀ t ∈ Ioo x y, f t ∉ Pivots γ

def Changes (g : I → Circle) (x y : I) : Prop :=
  ∃ L : I → ℝ, ContinuousOn L (Icc x y) ∧
    (∀ t ∈ Icc x y, Circle.exp (L t) = g t) ∧
    L x - cut 0 (g x) ≠ L y - cut 0 (g y)

/-- The whole intervening quadrant occurs in the open gap. -/
theorem Gap.hit {f : I → Position} {x y : I} (g : Gap γ f x y)
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2})
    (avoid : ∀ p ∈ Pivots γ, ∀ t ∈ Icc 0 (π/2), readPhase F p ≠ Circle.exp t)
    (chg : Changes (readPhase F ∘ f) x y) :
    ∀ t ∈ Icc 0 (π/2), ∃ s ∈ Ioo x y, readPhase F (f s) = Circle.exp t := by
  obtain ⟨L,cl,el,jump⟩ := chg
  have cz : ContinuousOn (readPhase F ∘ f) (Icc x y) :=
    cf.comp g.motion.1.snd.continuousOn (fun t _ => (g.motion.2.2.1 t).1)
  have eq (s) (hs : s ∈ Icc x y) :
      Circle.exp (-L s) = 1 / (readPhase F ∘ f) s := by
    rw [Circle.exp_neg,el s hs,one_div]
  intro t ht
  obtain ⟨s,hs,hit⟩ := quarter_hit isPreconnected_Icc cz cl.neg eq
    (left_mem_Icc.mpr g.lt.le) (right_mem_Icc.mpr g.lt.le)
    (avoid _ g.left) (avoid _ g.right) (by
      intro e
      apply jump
      linarith) ht
  have ls : x ≠ s := by intro e; subst s; exact avoid _ g.left t ht hit
  have rs : s ≠ y := by intro e; subst s; exact avoid _ g.right t ht hit
  exact ⟨s,⟨lt_of_le_of_ne hs.1 ls,lt_of_le_of_ne hs.2 rs⟩,hit⟩

/-- A nonzero lift change occurs on one gap. -/
theorem support_sweep (hγ : Continuous γ) (inj : Function.Injective γ)
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2})
    (ess : Essential ∅ (halfTest F))
    (avoid : ∀ p ∈ Pivots γ, ∀ t ∈ Icc 0 (π/2), readPhase F p ≠ Circle.exp t) :
    ∃ (f : I → Position) (x y : I), Gap γ f x y ∧
      Changes (readPhase F ∘ f) x y := by
  obtain ⟨U,b,orientation,cb,eb⟩ := lift_on_allowed hγ inj cf
  have eu : Essential ∅ U := by
    rcases orientation with rfl|rfl
    · exact ess
    · rintro ⟨l,cl,el,_⟩
      exact ess ⟨l ∘ Inv.inv,cl.comp continuous_inv,by intro z; simp [el],by simp⟩
  let L := fun p => b p + cut 0 (readPhase F p)
  have sub := pivot_allowed hγ inj
  have zc : ContinuousOn (readPhase F) (Allowed γ) :=
    cf.comp continuous_snd.continuousOn (fun _ h => h.1)
  have cl : ContinuousOn L (Pivots γ) := (cb.mono sub).add
    (cut_cont continuousOn_const (zc.mono sub)
      (fun p hp => avoid p hp 0 ⟨le_rfl,by positivity⟩))
  have el (p) (hp : p ∈ Pivots γ) : Circle.exp (L p) = U p.1 := by
    rw [show L p = _ from rfl,Circle.exp_add,eb p (sub hp),exp_cut,div_mul_cancel]
  obtain ⟨p,hp,r,hr,hn,fix,diff⟩ := unequal_pivots hγ eu cl el
  obtain ⟨f,hf,zero,one⟩ := move_support hγ inj hp hr hn fix
    (fun h => diff (congrArg L h))
  let T := f ⁻¹' Pivots γ
  have kt : IsClosed T := (compact_pivots hγ).isClosed.preimage hf.1
  have eq (t : I) (h : t ∈ T) : Circle.exp (L (f t)) = U (f 0).1 :=
    (el _ h).trans (congrArg U (hf.2.2.2.1 t))
  have z : (0:I) ∈ T := show f 0 ∈ Pivots γ from zero.symm ▸ hp
  have o : (1:I) ∈ T := show f 1 ∈ Pivots γ from one.symm ▸ hr
  obtain ⟨x,hx,y,hy,lt,openGap,jump⟩ := one_gap kt z o
    (cl.comp hf.1.continuousOn (fun _ ht => ht)) eq (by
      simp only [Function.comp_apply,zero,one]; exact diff)
  have cu : ContinuousOn (b ∘ f) (Icc x y) :=
    cb.comp hf.1.continuousOn (fun t _ => hf.2.2.1 t)
  have rel (t) (_ : t ∈ Icc x y) :
      Circle.exp ((b ∘ f) t) = U (f 0).1 / (readPhase F ∘ f) t := by
    rw [Function.comp_apply,eb _ (hf.2.2.1 t),hf.2.2.2.1]
    rfl
  refine ⟨f,x,y,⟨hf,lt,hx,hy,openGap⟩,?_⟩
  · let a := Complex.arg (U (f 0).1 : ℂ)
    refine ⟨fun s => a - (b ∘ f) s,continuousOn_const.sub cu,fun s hs => ?_,?_⟩
    · rw [Circle.exp_sub,rel s hs,Circle.exp_arg,div_div_cancel]
    · intro bad
      apply jump
      change _ - b (f x) - cut 0 (readPhase F (f x)) =
        _ - b (f y) - cut 0 (readPhase F (f y)) at bad
      simp only [Function.comp_apply,L]
      linarith

end SquarePeg.Support
