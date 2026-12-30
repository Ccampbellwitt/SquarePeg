import SquarePeg.ReturnSector
import SquarePeg.ForceComponent
import SquarePeg.BandLift
import SquarePeg.SupportCut

/-! Transfer of opposite signs on the equal-radius locus.
The two continuous readings on the actual passages are geometric inputs.
Only B and C remain marked throughout the resulting continuum. -/
noncomputable section
namespace SquarePeg.RadiusTransfer
open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

/-- A lift on the ambient domain would give equal angle increments on
the two passages. The four points need not lie on parametrized paths. -/
theorem incompatible_increments
    {U V L R : Set X} {l u v : X → ℝ} {a b c d : X}
    (ku : IsPreconnected U) (kv : IsPreconnected V)
    (kl : IsPreconnected L) (kr : IsPreconnected R)
    (cl : Continuous l) (cu : ContinuousOn u U) (cv : ContinuousOn v V)
    (ha : a ∈ U ∩ L) (hb : b ∈ U ∩ R) (hc : c ∈ V ∩ L) (hd : d ∈ V ∩ R)
    (eu : ∀ x ∈ U, Circle.exp (l x) = Circle.exp (u x))
    (ev : ∀ x ∈ V, Circle.exp (l x) = Circle.exp (v x))
    (left : ∀ x ∈ L, Circle.exp (l x) = Circle.exp (l a))
    (right : ∀ x ∈ R, Circle.exp (l x) = Circle.exp (l b))
    (diff : u b - u a ≠ v d - v c) : False := by
  have hU : l b - u b = l a - u a := by
    refine Support.constant_exp ku (l := fun x => l x - u x)
      (cl.continuousOn.sub cu) (v := 1) ?_ hb.1 ha.1
    intro x hx
    rw [Circle.exp_sub,eu x hx,div_self']
  have hV : l d - v d = l c - v c := by
    refine Support.constant_exp kv (l := fun x => l x - v x)
      (cl.continuousOn.sub cv) (v := 1) ?_ hd.1 hc.1
    intro x hx
    rw [Circle.exp_sub,ev x hx,div_self']
  have hL := Support.constant_exp kl cl.continuousOn left ha.2 hc.2
  have hR := Support.constant_exp kr cl.continuousOn right hb.2 hd.2
  exact diff (by linarith only [hU,hV,hL,hR])

/-- Localize an unavoidable zero with both opposite signs attained on
the prescribed trace T inside one continuum. -/
theorem localize {F T : Set X} {g : X → ℝ}
    (kf : IsCompact F) (ct : IsClosed T) (cg : Continuous g)
    (clear : ∀ x ∈ F ∩ T, g x ≠ 0)
    (hit : ∀ h : X → ℝ, Continuous h → EqOn h g T → ∃ x ∈ F, h x = 0) :
    ∃ S ⊆ F, IsCompact S ∧ IsConnected S ∧
      (∃ x ∈ S ∩ T, g x < 0) ∧ (∃ x ∈ S ∩ T, 0 < g x) := by
  let R (x : X) (t _v : I) := (t:ℝ) = 1/2 ∨ x ∈ T ∧ g x * ((t:ℝ)-1/2) ≤ 0
  have closed : ∀ u v : X → I, Continuous u → Continuous v →
      IsClosed {x ∈ F | R x (u x) (v x)} := by
    intro u v cu _
    have c : Continuous (fun x => (u x : ℝ)) := continuous_subtype_val.comp cu
    exact kf.isClosed.inter ((isClosed_eq c continuous_const).union
      (ct.inter (isClosed_le (cg.mul (c.sub continuous_const)) continuous_const)))
  have forces : ForceComponent.Forces F R := by
    intro u v cu _
    let q (x : X) := (u x : ℝ) - 1/2
    have cq : Continuous q := (continuous_subtype_val.comp cu).sub continuous_const
    by_contra hn
    have miss (x : X) (hx : x ∈ F) : ¬ R x (u x) (v x) := fun p => hn ⟨x,hx,p⟩
    let D := {x ∈ F | g x * q x ≤ 0}
    have cd : IsClosed D := kf.isClosed.inter (isClosed_le (cg.mul cq) continuous_const)
    have dis : Disjoint T D := disjoint_left.mpr fun x ht hd =>
      miss x hd.1 (Or.inr ⟨ht,hd.2⟩)
    obtain ⟨w,z,o,bound⟩ := exists_continuous_zero_one_of_isClosed ct cd dis
    let h (x : X) := (1-w x)*g x + w x*q x
    have ch : Continuous h :=
      ((continuous_const.sub w.continuous).mul cg).add (w.continuous.mul cq)
    have same : EqOn h g T := by
      intro x hx
      simp [h,z hx]
    obtain ⟨x,hx,eq⟩ := hit h ch same
    have nz : q x ≠ 0 := fun e => miss x hx (Or.inl (sub_eq_zero.mp e))
    by_cases bad : g x * q x ≤ 0
    · have one := o (show x ∈ D from ⟨hx,bad⟩)
      exact nz (by simpa [h,one] using eq)
    have p := lt_of_not_ge bad
    have root : (1-w x) * (g x*q x) + w x * (q x)^2 = 0 := by
      calc
        _ = h x * q x := by unfold h; ring
        _ = 0 := by rw [eq,zero_mul]
    have a := (bound x).1
    rcases a.eq_or_lt with hw | hw
    · rw [← hw] at root
      linarith only [root,p]
    have pos := mul_pos hw (sq_pos_of_ne_zero nz)
    have nonneg := mul_nonneg (sub_nonneg.mpr (bound x).2) p.le
    linarith only [root,pos,nonneg]
  obtain ⟨S,sub,ks,cs,allS⟩ := ForceComponent.component kf closed forces
  refine ⟨S,sub,ks,cs,?_,?_⟩
  · obtain ⟨x,hx,e⟩ := allS (fun _ => 1) (fun _ => 0) continuous_const continuous_const
    change (1:ℝ) = 1/2 ∨ x ∈ T ∧ g x * (1-1/2) ≤ 0 at e
    rcases e with impossible | ⟨ht,le⟩
    · norm_num at impossible
    exact ⟨x,⟨hx,ht⟩,lt_of_le_of_ne (by linarith only [le]) (clear x ⟨sub hx,ht⟩)⟩
  · obtain ⟨x,hx,e⟩ := allS (fun _ => 0) (fun _ => 0) continuous_const continuous_const
    change (0:ℝ) = 1/2 ∨ x ∈ T ∧ g x * (0-1/2) ≤ 0 at e
    rcases e with impossible | ⟨ht,le⟩
    · norm_num at impossible
    exact ⟨x,⟨hx,ht⟩,lt_of_le_of_ne (by linarith only [le]) (clear x ⟨sub hx,ht⟩).symm⟩

/-- F is the vanishing set of the imaginary part. If there is no
common phase lift on T, localize both signs of the real part on F. -/
theorem transfer {F T : Set X} {g f : X → ℝ}
    (H : I × X → X) (hH : Continuous H) (p : X)
    (h0 : ∀ x, H (0,x) = x) (h1 : ∀ x, H (1,x) = p)
    (kf : IsCompact F) (ct : IsClosed T) (cg : Continuous g) (cf : Continuous f)
    (zero : ∀ x, f x = 0 → x ∈ F)
    (clear : ∀ x ∈ F ∩ T, g x ≠ 0)
    (blocked : ¬ ∃ l : X → ℝ, Continuous l ∧ ∀ x ∈ T,
      (Circle.exp (l x) : ℂ) = Complex.mk (g x) (f x) / (‖Complex.mk (g x) (f x)‖ : ℂ)) :
    ∃ S ⊆ F, IsCompact S ∧ IsConnected S ∧
      (∃ x ∈ S ∩ T, g x < 0) ∧ (∃ x ∈ S ∩ T, 0 < g x) := by
  apply localize kf ct cg clear
  intro h ch same
  by_contra miss
  let z (x : X) := Complex.mk (h x) (f x)
  have cz : Continuous z := by
    have e : z = fun x => (h x : ℂ) + (f x : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [z]
    rw [e]
    exact (Complex.continuous_ofReal.comp ch).add
      ((Complex.continuous_ofReal.comp cf).mul continuous_const)
  have nz (x : X) : z x ≠ 0 := by
    intro eq
    exact miss ⟨x,zero x (congrArg Complex.im eq),congrArg Complex.re eq⟩
  let d (x : X) : Circle := ⟨z x / (‖z x‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr (nz x))])⟩
  have cd : Continuous d := by
    apply Continuous.subtype_mk
    exact cz.div (Complex.continuous_ofReal.comp cz.norm) (fun x =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz x)))
  obtain ⟨l,cl,el⟩ := Exchange.contraction_lift H hH p h0 h1 d cd
  apply blocked
  refine ⟨l,cl,fun x hx => ?_⟩
  rw [el x,← same hx] <;> rfl

/-- If the apex is kept away, the equal-radius zero identifies Q.
Membership of A in the curve is still needed for an inscribed square. -/
theorem corner {K : Type*} [TopologicalSpace K] [PreconnectedSpace K]
    {A B C Q : K → ℂ} (Z : ℂ)
    (ca : Continuous A) (cb : Continuous B)
    (hc : ∀ k, C k = A k + Complex.I * (B k - A k))
    (hq : ∀ k, Q k = B k + C k - A k)
    (apart : ∀ k, A k ≠ Z)
    (equal : ∀ k, ‖B k-Z‖^2 = ‖C k-Z‖^2)
    (i j : K) (low : ‖B i-Z‖^2 ≤ ‖B i-A i‖^2)
    (high : ‖B j-A j‖^2 ≤ ‖B j-Z‖^2) :
    ∃ k, Q k = Z := by
  let f (k : K) := ‖B k-Z‖^2 - ‖B k-A k‖^2
  have cf : Continuous f :=
    ((cb.sub continuous_const).norm.pow 2).sub ((cb.sub ca).norm.pow 2)
  obtain ⟨k,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ i)
    (mem_univ j) cf.continuousOn
    (show (0:ℝ) ∈ Icc (f i) (f j) from ⟨sub_nonpos.mpr low,sub_nonneg.mpr high⟩)
  have t : ‖B k-Z‖^2 = ‖B k-A k‖^2 := sub_eq_zero.mp e
  have r := ReturnSector.observer_residual (R := Z) (hc k) (hq k)
  rw [← equal k,t,sub_self,← two_mul,sub_self] at r
  refine ⟨k,?_⟩
  by_contra ne
  have pa := norm_pos_iff.mpr (sub_ne_zero.mpr (apart k))
  have pq := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have pos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (sq_pos_of_pos pa))
    (sq_pos_of_pos pq)
  linarith only [r,pos]

end SquarePeg.RadiusTransfer
end
