import SquarePeg.ArcReturnTrap

/-! A continuous order statistic for three moving marks on the parameter circle. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
open scoped unitInterval

def rankMid (a b c : ℝ) := max (min a b) (min (max a b) c)

theorem rankMid_one (a b c : ℝ) :
    rankMid a b c = a ∨ rankMid a b c = b ∨ rankMid a b c = c := by
  unfold rankMid
  rcases max_choice (min a b) (min (max a b) c) with h|h <;> rw [h]
  · exact (min_choice a b).imp_right Or.inl
  rcases min_choice (max a b) c with h|h <;> rw [h]
  · exact (max_choice a b).imp_right Or.inl
  exact .inr (.inr rfl)

theorem rankMid_neg {a b c : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0)
    (ab : a = 0 → b ≠ 0) (ac : a = 0 → c ≠ 0) (bc : b = 0 → c ≠ 0) :
    rankMid a b c < 0 := by
  unfold rankMid
  rcases ha.eq_or_lt with a0|an
  · exact max_lt (min_lt_of_right_lt (hb.lt_of_ne (ab a0)))
      (min_lt_of_right_lt (hc.lt_of_ne (ac a0)))
  refine max_lt (min_lt_of_left_lt an) ?_
  rcases hb.eq_or_lt with b0|bn
  · exact min_lt_of_right_lt (hc.lt_of_ne (bc b0))
  exact min_lt_of_left_lt (max_lt an bn)

theorem rankMid_flip (a b c : ℝ) :
    rankMid (-a) (-b) (-c) = - rankMid a b c := by
  unfold rankMid
  have nm (x y : ℝ) : min (-x) (-y) = -(max x y) := by
    rcases le_total x y with h|h
    · rw [min_eq_right (neg_le_neg h),max_eq_right h]
    rw [min_eq_left (neg_le_neg h),max_eq_left h]
  have mx (x y : ℝ) : max (-x) (-y) = -(min x y) := by
    rcases le_total x y with h|h
    · rw [max_eq_left (neg_le_neg h),min_eq_left h]
    rw [max_eq_right (neg_le_neg h),min_eq_right h]
  simp only [nm,mx]
  congr 1
  rw [min_max_distrib_left, min_eq_right ((min_le_left a b).trans (le_max_left a b))]

private theorem equal_real {a b : Circle} (h : (a:ℂ).re = (b:ℂ).re) :
    a = b ∨ a = b⁻¹ := by
  have u := congrArg (fun t : ℝ => (t:ℂ)) h
  simp only [Complex.re_eq_add_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv] at u
  have v : ((a:ℂ)-b)*((a:ℂ)-(b:ℂ)⁻¹) = 0 := by
    have w : (a:ℂ)+ (a:ℂ)⁻¹ = (b:ℂ)+(b:ℂ)⁻¹ := by linear_combination 2*u
    have e := mul_inv_cancel₀ (Circle.coe_ne_zero a)
    have f := mul_inv_cancel₀ (Circle.coe_ne_zero b)
    linear_combination (a:ℂ)*w - e + f
  rw [← Circle.coe_inv] at v
  exact (mul_eq_zero.mp v).imp (fun e => Circle.coe_injective (sub_eq_zero.mp e))
    (fun e => Circle.coe_injective (sub_eq_zero.mp e))

def reading (z : Circle) (h : ℝ) (w : Circle) : ℝ :=
  (↑(w / rot z (h/2)) : ℂ).re - (↑(z / rot z (h/2)) : ℂ).re

theorem reading_zero {z w : Circle} {h : ℝ} :
    reading z h w = 0 ↔ w = z ∨ w = rot z h := by
  have key : rot z h / rot z (h/2) = (z / rot z (h/2))⁻¹ := by
    have e := rot_add z (h/2) (h/2)
    rw [add_halves] at e
    rw [e]; unfold rot; rw [mul_div_cancel_left,inv_div,mul_div_cancel_left]
  unfold reading
  constructor
  · intro e
    rcases equal_real (sub_eq_zero.mp e) with h₁|h₂
    · exact .inl (div_left_inj.mp h₁)
    exact .inr (div_left_inj.mp (h₂.trans key.symm))
  rintro (rfl|rfl)
  · exact sub_self _
  rw [key,Circle.coe_inv_eq_conj,Complex.conj_re,sub_self]

theorem reading_left (z w : Circle) : reading z 0 w ≤ 0 := by
  unfold reading
  rw [zero_div,rot_zero,div_self',Circle.coe_one,Complex.one_re,sub_nonpos]
  simpa using Complex.re_le_norm (↑(w/z):ℂ)

theorem reading_right (z w : Circle) : reading z 1 w = - reading z 0 w := by
  have e : (↑(rot z (1/2)) : ℂ) = -(z:ℂ) := by
    unfold rot
    rw [show 2*π*(1/2)=π by ring,Circle.coe_mul,Circle.coe_exp,
      Complex.exp_pi_mul_I,mul_neg_one]
  unfold reading
  rw [zero_div,rot_zero,Circle.coe_div,Circle.coe_div,Circle.coe_div,Circle.coe_div,e,
    div_neg,div_neg,Complex.neg_re,Complex.neg_re]
  ring

def monitor (z : Circle) (h : ℝ) (a b c : Circle) :=
  rankMid (reading z h a) (reading z h b) (reading z h c)

theorem monitor_left (z : Circle) {a b c : Circle}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : monitor z 0 a b c < 0 := by
  have f (x : Circle) : reading z 0 x = 0 → x = z := by
    rw [reading_zero,rot_zero,or_self]; exact id
  exact rankMid_neg (reading_left _ _) (reading_left _ _) (reading_left _ _)
    (fun h k => ab ((f _ h).trans (f _ k).symm))
    (fun h k => ac ((f _ h).trans (f _ k).symm))
    (fun h k => bc ((f _ h).trans (f _ k).symm))

theorem monitor_right (z : Circle) {a b c : Circle}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 0 < monitor z 1 a b c := by
  unfold monitor
  rw [reading_right,reading_right,reading_right,rankMid_flip]
  exact neg_pos.mpr (monitor_left z ab ac bc)

theorem monitor_match {z a b c : Circle} {h : ℝ} (e : monitor z h a b c = 0) :
    (a = z ∨ a = rot z h) ∨ (b = z ∨ b = rot z h) ∨ (c = z ∨ c = rot z h) := by
  simp only [← reading_zero]
  unfold monitor at e
  exact (rankMid_one _ _ _).imp (fun f => f.symm.trans e)
    (Or.imp (fun f => f.symm.trans e) (fun f => f.symm.trans e))

theorem monitor_cont {B : Type*} [TopologicalSpace B]
    {a b c z : B → Circle} {h : B → ℝ} (ca : Continuous a) (cb : Continuous b)
    (cc : Continuous c) (cz : Continuous z) (ch : Continuous h) :
    Continuous fun u => monitor (z u) (h u) (a u) (b u) (c u) := by
  have m := rot_c cz (ch.div_const 2)
  have R {w : B → Circle} (cw : Continuous w) :
      Continuous fun u => reading (z u) (h u) (w u) :=
    (Complex.continuous_re.comp (continuous_subtype_val.comp (cw.div' m))).sub
      (Complex.continuous_re.comp (continuous_subtype_val.comp (cz.div' m)))
  exact ((R ca).min (R cb)).max (((R ca).max (R cb)).min (R cc))

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    {A B C : X → Circle}

theorem monitor_ends (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    (ab : ∀ x, A x ≠ B x) (ac : ∀ x, A x ≠ C x) (bc : ∀ x, B x ≠ C x) :
    ∃ l r : ℝ, 0 < l ∧ l ≤ 1/2 ∧ 1/2 ≤ r ∧ r < 1 ∧
      ∀ x z, monitor z l (A x) (B x) (C x) < 0 ∧
        0 < monitor z r (A x) (B x) (C x) := by
  let F := fun p : (X × Circle) × I =>
    monitor p.1.2 p.2.val (A p.1.1) (B p.1.1) (C p.1.1)
  have cf : Continuous F := monitor_cont (ca.comp (continuous_fst.comp continuous_fst))
    (cb.comp (continuous_fst.comp continuous_fst)) (cc.comp (continuous_fst.comp continuous_fst))
    (continuous_snd.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  let g := fun p : X × Circle => min (-F (p,0)) (F (p,1))
  have cg : Continuous g := (cf.comp (continuous_id.prodMk continuous_const)).neg.min
    (cf.comp (continuous_id.prodMk continuous_const))
  obtain ⟨p,_,best⟩ := isCompact_univ.exists_isMinOn univ_nonempty cg.continuousOn
  have gp : 0 < g p := lt_min
    (neg_pos.mpr (monitor_left _ (ab _) (ac _) (bc _)))
    (monitor_right _ (ab _) (ac _) (bc _))
  obtain ⟨δ,dp,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) (g p) gp
  let a := min (δ/2) (1/2)
  have ap : 0 < a := lt_min (by linarith) (by norm_num)
  have ah : a ≤ 1/2 := min_le_right _ _
  have ad : a < δ := (min_le_left _ _).trans_lt (by linarith)
  let l : I := ⟨a,ap.le,by linarith⟩
  let r : I := ⟨1-a,by linarith,by linarith⟩
  refine ⟨a,1-a,ap,ah,by linarith,by linarith,?_⟩
  intro x z
  have l0 : dist ((x,z),l) ((x,z),(0:I)) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨dp,by rw [Subtype.dist_eq,Real.dist_eq,show l.val = a from rfl,
      show (0:I).val = 0 from rfl,sub_zero,abs_of_pos ap]; exact ad⟩
  have r1 : dist ((x,z),(1:I)) ((x,z),r) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨dp,by rw [Subtype.dist_eq,Real.dist_eq,show r.val = 1-a from rfl,
      show (1:I).val = 1 from rfl,sub_sub_cancel,abs_of_pos ap]; exact ad⟩
  have lo := small l0
  have hi := small r1
  rw [Real.dist_eq] at lo hi
  have b : g p ≤ min (-F ((x,z),0)) (F ((x,z),1)) := best (mem_univ (x,z))
  change F ((x,z),l) < 0 ∧ 0 < F ((x,z),r)
  constructor
  · linarith [(abs_lt.mp lo).2,(le_min_iff.mp b).1]
  · linarith [(abs_lt.mp hi).2,(le_min_iff.mp b).2]

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def AlignedMarks (γ : Circle → ℂ) (ρ : ℂ → ℝ)
    (dir : Bool) (a b c : Circle) (h : ℝ) (z : Circle) (t : I × I) : Prop :=
  h ∈ Ioo (0:ℝ) 1 ∧ Returns γ ρ dir h z t ∧ monitor z h a b c = 0 ∧
    ((a = z ∨ a = rot z h) ∨ (b = z ∨ b = rot z h) ∨ (c = z ∨ c = rot z h))

/-- A single connected set of matches, projecting onto the whole prescribed
family of three distinct moving marks. The triangle uses the interior sign. -/
theorem median_cover (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    (ab : ∀ x, A x ≠ B x) (ac : ∀ x, A x ≠ C x) (bc : ∀ x, B x ≠ C x) :
    ∃ dir : Bool, ∃ K : Set (X × ((ℝ × Circle) × I × I)), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, AlignedMarks γ ρ dir (A p.1) (B p.1) (C p.1)
        p.2.1.1 p.2.1.2 p.2.2) ∧ ∀ x, ∃ y, (x,y) ∈ K := by
  obtain ⟨l,r,lp,lh,rh,rp,ends⟩ := monitor_ends ca cb cc ab ac bc
  have lr := lh.trans rh
  haveI : ConnectedSpace (Icc l r) := isConnected_iff_connectedSpace.mp (isConnected_Icc lr)
  have m : Icc l r ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo lp rp
  have nz (t : Icc l r) (w : Circle) :
      residual ρ (γ w) (γ (rot w t.val)) ≠ 0 := fun e =>
    miss (square_of_zero bd (mem_range_self _) (mem_range_self _)
      (inj.ne (rot_ne w (m t.property))) e)
  let a : Icc l r := ⟨1/2,lh,rh⟩
  obtain ⟨dir,S,cs,con,hits,onto⟩ := side_sweep c cr pos bd Subtype.val
    continuous_subtype_val nz a wrap
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp con
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  obtain ⟨z,t,ht⟩ := onto ⟨l,le_rfl,lr⟩
  obtain ⟨w,u,hu⟩ := onto ⟨r,lr,le_rfl⟩
  let left : S := ⟨_,ht⟩
  let right : S := ⟨_,hu⟩
  let v : X × S → Circle := fun p => p.2.val.1.2
  let h : X × S → ℝ := fun p => p.2.val.1.1.val
  have cp : Continuous (fun p : X × S => p.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cv : Continuous v := continuous_snd.comp cp
  have ch : Continuous h := continuous_subtype_val.comp (continuous_fst.comp cp)
  let F := fun p : X × S => monitor (v p) (h p) (A p.1) (B p.1) (C p.1)
  have cf : Continuous F := monitor_cont (ca.comp continuous_fst)
    (cb.comp continuous_fst) (cc.comp continuous_fst) cv ch
  obtain ⟨L,cl,cn,root,proj⟩ := Exchange.continuum_projection F cf left right
    (fun x => (ends x z).1) (fun x => (ends x w).2)
  let j := fun p : X × S => (p.1,(h p,v p),p.2.val.2)
  have cj : Continuous j := continuous_fst.prodMk ((ch.prodMk cv).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  refine ⟨dir,j '' L,cl.image cj,cn.image _ cj.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨m p.2.val.1.1.property,hits _ p.2.property,
      root _ hp,monitor_match (root _ hp)⟩
  intro x
  obtain ⟨y,hy⟩ := proj x
  exact ⟨_,_,hy,rfl⟩

end SquarePeg.ArcReturn
