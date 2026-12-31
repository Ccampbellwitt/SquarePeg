import SquarePeg.RadialReach
import SquarePeg.ForceComponent

/-! A full interval of angles on a single boundary subarc. First move
the threshold as an arbitrary continuous function of the observer.
Then localize all these tests to one connected set. -/
noncomputable section
namespace SquarePeg.ReturnBand
open Set RadialReach ForceComponent
open scoped unitInterval

variable {B : Type*} [MetricSpace B] [CompactSpace B] [PreconnectedSpace B]
  {f g : B × I → ℝ} {l h : ℝ}

/-- f is V minus 180. The bounds on g at the witness apply only
at f = 0. There need be no bound away from that zero set. -/
theorem moving_level (cf : Continuous f) (cg : Continuous g)
    (start : ∀ b, 0 < f (b,0) ∧ h < g (b,0)) (stop : ∀ b, f (b,1) < 0)
    (apart : ∀ x, f x = 0 → g x ∉ Icc l h)
    (a : B) (witness : ∀ t, f (a,t) = 0 → g (a,t) < l)
    (u : I → ℝ) (cu : Continuous u) (hu : ∀ t, u t ∈ Icc l h) (b : B) :
    ∃ t : I, g (b,t) = u t ∧ 0 < f (b,t) := by
  obtain ⟨S,_,_,full,ok⟩ := ray_lift a cf (cg.sub (cu.comp continuous_snd))
    (fun x => ⟨(start x).1,sub_pos.mpr ((hu 0).2.trans_lt (start x).2)⟩)
    stop (fun x e d => apart x e (by rw [sub_eq_zero.mp d]; exact hu _))
    (fun t e => sub_neg.mpr ((witness t e).trans_le (hu t).1))
  obtain ⟨⟨y,t⟩,hy,eq⟩ := (show b ∈ Prod.fst '' S by rw [full]; trivial)
  change y = b at eq
  subst y
  exact ⟨t,sub_eq_zero.mp (ok _ hy).1,(ok _ hy).2⟩

/-- No loss of connectedness when the chosen angle interval depends
on the current base triangle. -/
theorem full_band (cf : Continuous f) (cg : Continuous g) (lh : l ≤ h)
    (start : ∀ b, 0 < f (b,0) ∧ h < g (b,0)) (stop : ∀ b, f (b,1) < 0)
    (apart : ∀ x, f x = 0 → g x ∉ Icc l h)
    (a : B) (witness : ∀ t, f (a,t) = 0 → g (a,t) < l) (b : B) :
    ∃ J : Set I, IsCompact J ∧ IsConnected J ∧
      (∀ t ∈ J, 0 < f (b,t)) ∧ (fun t => g (b,t)) '' J = Icc l h := by
  let F (t : I) := f (b,t)
  let G (t : I) := g (b,t)
  have cF : Continuous F := cf.comp (continuous_const.prodMk continuous_id)
  have cG : Continuous G := cg.comp (continuous_const.prodMk continuous_id)
  let K := {t | 0 ≤ F t} ∩ G ⁻¹' Icc l h
  have closed : IsClosed K :=
    (isClosed_le continuous_const cF).inter (isClosed_Icc.preimage cG)
  let val (x : I) := l + (x:ℝ)*(h-l)
  have cval : Continuous val := by unfold val; fun_prop
  have rng (x : I) : val x ∈ Icc l h := by
    unfold val
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg x.2.1 (sub_nonneg.mpr lh))
    linarith [mul_le_mul_of_nonneg_right x.2.2 (sub_nonneg.mpr lh)]
  let R (t x _y : I) := G t = val x
  have force : Forces K R := by
    intro u v cu _
    obtain ⟨t,eq,p⟩ := moving_level cf cg start stop apart a witness
      (val ∘ u) (cval.comp cu) (fun t => rng (u t)) b
    exact ⟨t,⟨p.le,show g (b,t) ∈ Icc l h by rw [eq]; exact rng _⟩,eq⟩
  obtain ⟨J,sub,cj,kj,forceJ⟩ := ForceComponent.component closed.isCompact
    (R := R) (fun u v cu _ => closed.inter (isClosed_eq cG (cval.comp cu))) force
  refine ⟨J,cj,kj,fun t ht => ?_,Subset.antisymm (image_subset_iff.mpr
    (fun t ht => (sub ht).2)) ?_⟩
  · exact lt_of_le_of_ne (sub ht).1 (fun e => apart (b,t) e.symm (sub ht).2)
  obtain ⟨x,hx,lo⟩ := forceJ (fun _ => 0) (fun _ => 0) continuous_const continuous_const
  obtain ⟨y,hy,hi⟩ := forceJ (fun _ => 1) (fun _ => 0) continuous_const continuous_const
  change G x = val 0 at lo
  change G y = val 1 at hi
  simp [val] at lo hi
  have z : Icc (G x) (G y) ⊆ G '' J :=
    kj.isPreconnected.intermediate_value hx hy cG.continuousOn
  rw [lo,hi] at z
  exact z

/-- In coordinates with C = m > 0, every outward displacement making
an angle of cosine at least 1/4 is controlled by the radial excess. -/
theorem width {m N : ℝ} {W : ℂ} (outer : m < W.re) (bound : ‖W‖ ≤ N)
    (cone : ‖W - (m : ℂ)‖ ≤ 4 * (W.re - m)) :
    m < ‖W‖ ∧ ‖W - (m : ℂ)‖ ≤ 4 * (N - m) := by
  have a := Complex.re_le_norm W
  exact ⟨outer.trans_le a,cone.trans (by linarith)⟩

/-- A return through an intervening point near zero forces a long
subarc even when the side at the outer configuration collapses. -/
theorem detour {C V W : ℂ} {m N p K : ℝ} (radius : ‖C‖ = m)
    (small : ‖V‖ ≤ p) (width' : ‖W-C‖ ≤ 4 * (N-m))
    (pos : 0 ≤ K) (turning : ‖C-V‖ ≤ K * ‖W-C‖) : m-p ≤ 4*K*(N-m) := by
  have triangle := norm_add_le (C-V) V
  rw [sub_add_cancel,radius] at triangle
  linarith only [small,triangle,turning,mul_le_mul_of_nonneg_left width' pos]


/-- The crossing direction is reversed here. The test changes sign
across the connected base B for every observer t. One connected set of
joint zeros covers all observers, even if B is not path connected. -/
theorem across_observers (cf : Continuous f) (a b : B)
    (lo : ∀ t, f (a,t) < 0) (hi : ∀ t, 0 < f (b,t)) :
    ∃ S : Set (B × I), IsCompact S ∧ IsConnected S ∧ Prod.snd '' S = univ ∧
      ∀ x ∈ S, f x = 0 := by
  let L (x : B × I) : ℝ := 3*(x.2:ℝ)-1
  have cL : Continuous L := by unfold L; fun_prop
  let P (x : B × I) : B × I := (x.1,projIcc 0 1 zero_le_one (L x))
  have cP : Continuous P := continuous_fst.prodMk (continuous_projIcc.comp cL)
  let K := {x | f (P x) = 0}
  have closed : IsClosed K := isClosed_eq (cf.comp cP) continuous_const
  let R (x : B × I) (t _v : I) := L x = (t:ℝ)
  have force : Forces K R := by
    intro u _v cu _
    let F (x : B × I) := (u x:ℝ) - L x
    have c : Continuous F := (continuous_subtype_val.comp cu).sub cL
    have start (y : B) : 0 < F (y,0) := by
      change 0 < (u (y,0):ℝ) - (3*0-1)
      linarith [(u (y,0)).2.1]
    have stop (y : B) : F (y,1) < 0 := by
      change (u (y,1):ℝ) - (3*1-1) < 0
      linarith [(u (y,1)).2.2]
    obtain ⟨T,_,kt,full⟩ := DiagonalFibers.connected_lift a c start stop
    obtain ⟨x,hx,ex⟩ := (show a ∈ (fun z : LocalDegree.Zeros F => z.val.1) '' T by
      rw [full]; trivial)
    obtain ⟨y,hy,ey⟩ := (show b ∈ (fun z : LocalDegree.Zeros F => z.val.1) '' T by
      rw [full]; trivial)
    have c' : Continuous (fun z : LocalDegree.Zeros F => f (P z.val)) :=
      (cf.comp cP).comp continuous_subtype_val
    have left : f (P x.val) < 0 := by
      change x.val.1 = a at ex
      change f (x.val.1,projIcc 0 1 zero_le_one (L x.val)) < 0
      rw [ex]
      exact lo _
    have right : 0 < f (P y.val) := by
      change y.val.1 = b at ey
      change 0 < f (y.val.1,projIcc 0 1 zero_le_one (L y.val))
      rw [ey]
      exact hi _
    obtain ⟨z,_,eq⟩ := kt.isPreconnected.intermediate_value hx hy c'.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨left.le,right.le⟩)
    exact ⟨z.val,eq,(sub_eq_zero.mp z.property).symm⟩
  obtain ⟨J,sj,cj,kj,forceJ⟩ := ForceComponent.component closed.isCompact
    (R := R) (fun u v cu _ => closed.inter
      (isClosed_eq cL (continuous_subtype_val.comp cu))) force
  refine ⟨P '' J,cj.image cP,kj.image _ cP.continuousOn,eq_univ_of_forall ?_,?_⟩
  · intro t
    obtain ⟨x,hx,e⟩ := forceJ (fun _ => t) (fun _ => 0) continuous_const continuous_const
    change L x = (t:ℝ) at e
    refine ⟨P x,⟨x,hx,rfl⟩,?_⟩
    change projIcc 0 1 zero_le_one (L x) = t
    rw [e,projIcc_val]
  rintro _ ⟨x,hx,rfl⟩
  exact sj hx

/-- Prescribe both an angular level f and an observer position g. The
bounds on the position at the two witnesses apply only inside the band.
One continuum meets all continuous pairs of targets. -/
theorem observer_rectangle (cf : Continuous f) (cg : Continuous g)
    (start : ∀ b, 1 < f (b,0)) (stop : ∀ b, f (b,1) < 0) (a b : B)
    (lo : ∀ t, f (a,t) ∈ Icc (0:ℝ) 1 → g (a,t) < 0)
    (hi : ∀ t, f (b,t) ∈ Icc (0:ℝ) 1 → 1 < g (b,t)) :
    ∃ S : Set (B × I), IsCompact S ∧ IsConnected S ∧
      (∀ x ∈ S, f x ∈ Icc (0:ℝ) 1 ∧ g x ∈ Icc (0:ℝ) 1) ∧
      Forces S (fun x u v => f x = (u:ℝ) ∧ g x = (v:ℝ)) := by
  let K := {x | f x ∈ Icc (0:ℝ) 1 ∧ g x ∈ Icc (0:ℝ) 1}
  have ck : IsClosed K := (isClosed_Icc.preimage cf).inter (isClosed_Icc.preimage cg)
  let R (x : B × I) (u v : I) := f x = (u:ℝ) ∧ g x = (v:ℝ)
  have force : Forces K R := by
    intro u v cu cv
    let F (x : B × I) := f x - (u x:ℝ)
    have cF : Continuous F := cf.sub (continuous_subtype_val.comp cu)
    have left (y : B) : 0 < F (y,0) :=
      sub_pos.mpr (lt_of_le_of_lt (u (y,0)).2.2 (start y))
    have right (y : B) : F (y,1) < 0 :=
      sub_neg.mpr (lt_of_lt_of_le (stop y) (u (y,1)).2.1)
    obtain ⟨T,_,kt,full⟩ := DiagonalFibers.connected_lift a cF left right
    obtain ⟨x,hx,ex⟩ := (show a ∈ (fun z : LocalDegree.Zeros F => z.val.1) '' T by
      rw [full]; trivial)
    obtain ⟨y,hy,ey⟩ := (show b ∈ (fun z : LocalDegree.Zeros F => z.val.1) '' T by
      rw [full]; trivial)
    have band (z : LocalDegree.Zeros F) : f z.val ∈ Icc (0:ℝ) 1 := by
      have e : f z.val = (u z.val:ℝ) := sub_eq_zero.mp z.property
      rw [e]
      exact (u z.val).property
    let G (z : LocalDegree.Zeros F) := g z.val - (v z.val:ℝ)
    have cG : Continuous G := (cg.sub (continuous_subtype_val.comp cv)).comp
      continuous_subtype_val
    have low : G x < 0 := by
      refine sub_neg.mpr (lt_of_lt_of_le ?_ (v x.val).2.1)
      have e : x.val = (a,x.val.2) := Prod.ext ex rfl
      have h := band x
      rw [e] at h ⊢
      exact lo _ h
    have high : 0 < G y := by
      refine sub_pos.mpr (lt_of_le_of_lt (v y.val).2.2 ?_)
      have e : y.val = (b,y.val.2) := Prod.ext ey rfl
      have h := band y
      rw [e] at h ⊢
      exact hi _ h
    obtain ⟨z,_,eq⟩ := kt.isPreconnected.intermediate_value hx hy cG.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨low.le,high.le⟩)
    have eg : g z.val = (v z.val:ℝ) := sub_eq_zero.mp eq
    have hg : g z.val ∈ Icc (0:ℝ) 1 := by rw [eg]; exact (v z.val).property
    exact ⟨z.val,⟨band z,hg⟩,sub_eq_zero.mp z.property,eg⟩
  obtain ⟨S,ss,cs,ks,fs⟩ := ForceComponent.component ck.isCompact
    (R := R) (fun u v cu cv => ck.inter ((isClosed_eq cf
      (continuous_subtype_val.comp cu)).inter (isClosed_eq cg
        (continuous_subtype_val.comp cv)))) force
  exact ⟨S,cs,ks,fun _ hx => ss hx,fs⟩

end SquarePeg.ReturnBand
