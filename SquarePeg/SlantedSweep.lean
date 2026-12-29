import SquarePeg.MovingVertex

/-! # A support sweep with two different normals

The right contact maximizes x and the other contact maximizes kx+y.
The chord is permitted to reverse its horizontal order along the arc.
-/
noncomputable section
namespace SquarePeg.Slanted
open Set Real Support Exchange RelativePhase AlignedIncidence
open scoped unitInterval

def back (k : ℝ) (n : Circle) (z : ℂ) := -(k * depth n z + (z / (n : ℂ)).im)

theorem back_sub (k : ℝ) (n : Circle) (z w : ℂ) :
    back k n (z-w) = back k n z - back k n w := by
  simp only [back,depth_sub,sub_div,Complex.sub_im]
  ring

theorem back_cont (k : ℝ) : Continuous (fun p : Circle × ℂ => back k p.1 p.2) :=
  ((continuous_const.mul depth_cont).add (Complex.continuous_im.comp
    (continuous_snd.div (continuous_coe continuous_fst) (fun p => p.1.coe_ne_zero)))).neg

def admissible (k : ℝ) (γ : Circle → ℂ) : Set Position :=
  {p | p.2.1 ≠ p.2.2 ∧ (0 ≤ depth p.1 (γ p.2.2 - γ p.2.1) ∨
      0 ≤ back k p.1 (γ p.2.2 - γ p.2.1))}

def pairs (k : ℝ) (γ : Circle → ℂ) : Set Position :=
  {p | ∀ v : Circle, back k p.1 (γ p.2.1) ≤ back k p.1 (γ v) ∧
      depth p.1 (γ v) ≤ depth p.1 (γ p.2.2)}

def Separate (k : ℝ) (γ : Circle → ℂ) := ∀ p ∈ pairs k γ, p.2.1 ≠ p.2.2

variable {k : ℝ} {γ : Circle → ℂ} {p r : Position} {F : Circle → Circle → Circle}

theorem allowed (sep : Separate k γ) : pairs k γ ⊆ admissible k γ := by
  intro p hp
  exact ⟨sep _ hp,.inl (by rw [depth_sub]; exact sub_nonneg.mpr (hp p.2.1).2)⟩

def rot (k : ℝ) : Circle := bearing (⟨1,k+1⟩ : ℂ)

/-- In the frame n the omitted ray points along (-1,k+1). -/
theorem slit (inj : Function.Injective γ) (hp : p ∈ admissible k γ) :
    (γ p.2.2 - γ p.2.1) / ((p.1 / rot k : Circle) : ℂ) ∈ Complex.slitPlane := by
  let w := (γ p.2.2 - γ p.2.1) / (p.1 : ℂ)
  have nz : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr (inj.ne hp.1.symm)) p.1.coe_ne_zero
  have ok : 0 ≤ w.re ∨ 0 ≤ -(k * w.re + w.im) := hp.2
  rw [Circle.coe_div,div_div_eq_mul_div,mul_div_right_comm]
  change w * (rot k : ℂ) ∈ Complex.slitPlane
  let a : ℂ := ⟨1,k+1⟩
  have eq : (‖a‖ : ℂ) * (w * (rot k : ℂ)) = w * a := by
    rw [mul_left_comm,show (‖a‖ : ℂ) * (rot k : ℂ) = a from Exchange.radial a]
  apply Complex.mem_slitPlane_iff.mpr
  by_contra! h
  have hy : w.re*(k+1) + w.im = 0 := by
    have e := congrArg Complex.im eq
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,h.2] at e
    simpa [a,Complex.mul_im] using e.symm
  have hx : 0 ≤ w.re := by rcases ok with e|e <;> linarith
  have hx' : 0 < w.re := hx.lt_of_ne (by
    intro e
    exact nz (Complex.ext e.symm (by simp [e.symm] at hy; exact hy)))
  have neg : (w * a).re ≤ 0 := by
    rw [← eq,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg a) h.1
  change w.re * 1 - w.im * (k+1) ≤ 0 at neg
  nlinarith [mul_nonneg hx (sq_nonneg (k+1)),congrArg (fun t : ℝ => t*(k+1)) hy]

theorem compare_phase (hγ : Continuous γ) (inj : Function.Injective γ)
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2})
    (ess : Essential ∅ (halfTest F)) (k : ℝ) :
    ∃ (U : Circle → Circle) (b : Position → ℝ),
      Essential ∅ U ∧ ContinuousOn b (admissible k γ) ∧
      ∀ p ∈ admissible k γ, Circle.exp (b p) = U p.1 / readPhase F p := by
  classical
  let n : admissible k γ → Circle := fun p => p.val.1 / rot k
  let q : admissible k γ → Circle := fun p => p.val.2.1
  let c : admissible k γ → Circle := fun p => p.val.2.2
  obtain ⟨U,l,eu,cl,eq⟩ := normal_phase_slit hγ inj (q := q) (c := c) (n := n)
    (by unfold q; fun_prop) (by unfold c; fun_prop) (by unfold n; fun_prop)
    (fun p => p.property.1) (fun p => slit inj p.property) cf
  have essential : Essential ∅ U := by
    rcases eu with rfl|rfl
    · exact ess
    · rintro ⟨l,cl,el,_⟩
      exact ess ⟨l ∘ Inv.inv,cl.comp continuous_inv,by intro z; simp [el],by simp⟩
  let b := fun p : Position => if h : p ∈ admissible k γ then l ⟨p,h⟩ else 0
  refine ⟨fun y => U (y / rot k),b,?_,continuousOn_iff_continuous_restrict.mpr ?_,fun p hp => ?_⟩
  · rintro ⟨g,cg,eg,_⟩
    exact essential ⟨fun y => g (y * rot k),cg.comp (continuous_id.mul continuous_const),
      by intro y; simpa using eg (y * rot k),by simp⟩
  · have e : (admissible k γ).restrict b = l := by funext p; simp [b,p.property]
    rw [e]
    exact cl
  · rw [show b p = l ⟨p,hp⟩ by simp [b,hp]]
    exact eq ⟨p,hp⟩

theorem compact_pairs (k : ℝ) (hγ : Continuous γ) : IsCompact (pairs k γ) := by
  have a := (back_cont k).comp (continuous_fst.prodMk
    (hγ.comp (continuous_fst.comp continuous_snd)) : Continuous
      (fun p : Position => (p.1,γ p.2.1)))
  have b := depth_cont.comp (continuous_fst.prodMk
    (hγ.comp (continuous_snd.comp continuous_snd)) : Continuous
      (fun p : Position => (p.1,γ p.2.2)))
  apply IsClosed.isCompact
  rw [show pairs k γ = ⋂ v : Circle, {p : Position |
      back k p.1 (γ p.2.1) ≤ back k p.1 (γ v) ∧
      depth p.1 (γ v) ≤ depth p.1 (γ p.2.2)} by ext; simp [pairs]]
  refine isClosed_iInter fun v => ?_
  have c := depth_cont.comp (continuous_fst.prodMk continuous_const :
    Continuous (fun p : Position => (p.1,γ v)))
  have d := (back_cont k).comp (continuous_fst.prodMk continuous_const :
    Continuous (fun p : Position => (p.1,γ v)))
  exact (isClosed_le a d).inter (isClosed_le c b)

theorem has_pair (k : ℝ) (hγ : Continuous γ) (n : Circle) : ∃ p ∈ pairs k γ, p.1 = n := by
  have c : Continuous (fun x => depth n (γ x)) :=
    depth_cont.comp (continuous_const.prodMk hγ)
  have d : Continuous (fun x => back k n (γ x)) :=
    (back_cont k).comp (continuous_const.prodMk hγ)
  obtain ⟨x,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty d.continuousOn
  obtain ⟨y,_,hi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty c.continuousOn
  exact ⟨(n,x,y),fun v => ⟨lo (mem_univ v),hi (mem_univ v)⟩,rfl⟩

theorem unequal_pairs (hγ : Continuous γ) {U : Circle → Circle} (eu : Essential ∅ U)
    {l : Position → ℝ} (cl : ContinuousOn l (pairs k γ))
    (e : ∀ p ∈ pairs k γ, Circle.exp (l p) = U p.1) :
    ∃ p ∈ pairs k γ, ∃ r ∈ pairs k γ, p.1 = r.1 ∧
      (p.2.1 = r.2.1 ∨ p.2.2 = r.2.2) ∧ l p ≠ l r := by
  by_contra! no
  have same (p) (hp : p ∈ pairs k γ) (r) (hr : r ∈ pairs k γ) (he : p.1 = r.1) :
      l p = l r := by
    let z := (p.1,p.2.1,r.2.2)
    have hz : z ∈ pairs k γ := by
      intro v
      refine ⟨(hp v).1,?_⟩
      change depth p.1 (γ v) ≤ depth p.1 (γ r.2.2)
      rw [he]
      exact (hr v).2
    exact (no p hp z hz rfl (.inl rfl)).trans (no z hz r hr he (.inr rfl))
  haveI : CompactSpace (pairs k γ) := isCompact_iff_compactSpace.mp (compact_pairs k hγ)
  let f : pairs k γ → Circle := fun p => p.val.1
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  have onto : Function.Surjective f := by
    intro n
    obtain ⟨p,hp,ep⟩ := has_pair k hγ n
    exact ⟨⟨p,hp⟩,ep⟩
  choose sel ek using onto
  let b := fun n => l (sel n).val
  have cb : Continuous b := by
    apply (cf.isClosedMap.isQuotientMap cf (fun n => ⟨sel n,ek n⟩)).continuous_iff.mpr
    have eq : b ∘ f = (pairs k γ).restrict l := by
      ext p
      exact same _ (sel (f p)).property p.val p.property (ek _)
    rw [eq]
    exact cl.restrict
  apply eu
  refine ⟨b,cb,fun n => ?_,by simp⟩
  exact (e _ (sel n).property).trans (congrArg U (ek n))

/-- The two alternatives record the moving endpoint unambiguously. -/
def Motion (k : ℝ) (γ : Circle → ℂ) (f : I → Position) : Prop :=
  Continuous f ∧ Function.Injective f ∧ (∀ t, f t ∈ admissible k γ) ∧
  (∀ t, (f t).1 = (f 0).1) ∧
  ((∀ t, (f t).2.1 = (f 0).2.1) ∨ ∀ t, (f t).2.2 = (f 0).2.2)

theorem move_contact (sep : Separate k γ)
    (hp : p ∈ pairs k γ) (hr : r ∈ pairs k γ) (hn : p.1 = r.1)
    (fixed : p.2.1 = r.2.1 ∨ p.2.2 = r.2.2) (diff : p ≠ r) :
    ∃ f : I → Position, Motion k γ f ∧ f 0 = p ∧ f 1 = r := by
  have ne := (allowed sep hp).1
  have ne' := (allowed sep hr).1
  rcases fixed with l|u
  · have d : p.2.2 ≠ r.2.2 := fun e => diff (Prod.ext hn (Prod.ext l e))
    obtain ⟨a,ca,ia,z,o,avoid⟩ := avoiding_arc ne.symm (l.symm ▸ ne'.symm) d
    refine ⟨fun t => (p.1,p.2.1,a t),⟨continuous_const.prodMk (continuous_const.prodMk ca),
      fun _ _ e => ia (congrArg (fun s : Position => s.2.2) e),?_,fun _ => rfl,
      .inl (fun _ => rfl)⟩,Prod.ext rfl (Prod.ext rfl z),Prod.ext hn (Prod.ext l o)⟩
    intro t
    exact ⟨(avoid t).symm,Or.inr (by dsimp; rw [back_sub]; exact sub_nonneg.mpr (hp (a t)).1)⟩
  · have d : p.2.1 ≠ r.2.1 := fun e => diff (Prod.ext hn (Prod.ext e u))
    obtain ⟨a,ca,ia,z,o,avoid⟩ := avoiding_arc ne (u.symm ▸ ne') d
    refine ⟨fun t => (p.1,a t,p.2.2),⟨continuous_const.prodMk (ca.prodMk continuous_const),
      fun _ _ e => ia (congrArg (fun s : Position => s.2.1) e),?_,fun _ => rfl,
      .inr (fun _ => rfl)⟩,Prod.ext rfl (Prod.ext z rfl),Prod.ext hn (Prod.ext o u)⟩
    intro t
    exact ⟨avoid t,Or.inl (by dsimp; rw [depth_sub]; exact sub_nonneg.mpr (hp (a t)).2)⟩

structure Gap (k : ℝ) (γ : Circle → ℂ) (f : I → Position) (x y : I) : Prop where
  motion : Motion k γ f
  lt : x < y
  left : f x ∈ pairs k γ
  right : f y ∈ pairs k γ
  between : ∀ t ∈ Ioo x y, f t ∉ pairs k γ

/-- The whole intervening quadrant occurs in the open gap. -/
theorem Gap.hit {f : I → Position} {x y : I} (g : Gap k γ f x y)
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2})
    (avoid : ∀ p ∈ pairs k γ, ∀ t ∈ Icc 0 (π/2), readPhase F p ≠ Circle.exp t)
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
theorem sweep (sep : Separate k γ) (hγ : Continuous γ) (inj : Function.Injective γ)
    (cf : ContinuousOn (fun p : Circle × Circle => F p.1 p.2) {p | p.1 ≠ p.2})
    (ess : Essential ∅ (halfTest F))
    (avoid : ∀ p ∈ pairs k γ, ∀ t ∈ Icc 0 (π/2), readPhase F p ≠ Circle.exp t) :
    ∃ (f : I → Position) (x y : I), Gap k γ f x y ∧
      Changes (readPhase F ∘ f) x y := by
  obtain ⟨U,b,eu,cb,eb⟩ := compare_phase hγ inj cf ess k
  let L := fun p => b p + cut 0 (readPhase F p)
  have sub := allowed sep
  have zc : ContinuousOn (readPhase F) (admissible k γ) :=
    cf.comp continuous_snd.continuousOn (fun _ h => h.1)
  have cl : ContinuousOn L (pairs k γ) := (cb.mono sub).add
    (cut_cont continuousOn_const (zc.mono sub)
      (fun p hp => avoid p hp 0 ⟨le_rfl,by positivity⟩))
  have el (p) (hp : p ∈ pairs k γ) : Circle.exp (L p) = U p.1 := by
    rw [show L p = _ from rfl,Circle.exp_add,eb p (sub hp),exp_cut,div_mul_cancel]
  obtain ⟨p,hp,r,hr,hn,fix,diff⟩ := unequal_pairs hγ eu cl el
  obtain ⟨f,hf,zero,one⟩ := move_contact sep hp hr hn fix
    (fun h => diff (congrArg L h))
  let T := f ⁻¹' pairs k γ
  have kt : IsClosed T := (compact_pairs k hγ).isClosed.preimage hf.1
  have eq (t : I) (h : t ∈ T) : Circle.exp (L (f t)) = U (f 0).1 :=
    (el _ h).trans (congrArg U (hf.2.2.2.1 t))
  have z : (0:I) ∈ T := show f 0 ∈ pairs k γ from zero.symm ▸ hp
  have o : (1:I) ∈ T := show f 1 ∈ pairs k γ from one.symm ▸ hr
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

end SquarePeg.Slanted
