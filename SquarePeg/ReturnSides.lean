import SquarePeg.RootProjection
import SquarePeg.PairedSigns
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.DenselyOrdered

/-! Crossing in the half-plane of ordered sides and the common limiting
gap. The tip comparison, attachments and disk estimate are paper inputs. -/
noncomputable section
namespace SquarePeg.ReturnSides
open Set

/-- Use horizontal coordinate and nonnegative height. -/
def level (b : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 - b)^2 + p.2

theorem level_identity (u b d : ℝ) (y : ℝ × ℝ) :
    level b y * level d (u,0) - level d y * level b (u,0) =
    (d-b) * ((d-u) * (level b y - level b (u,0)) - (u-b) * level u y) := by
  simp only [level]
  ring

private theorem pos_of_away {p : ℝ × ℝ} {b : ℝ} (hp : 0 ≤ p.2) (ne : p ≠ (b,0)) :
    0 < level b p := by
  by_cases e : p.1 = b
  · have ht : 0 < p.2 := lt_of_le_of_ne hp (fun f => ne (Prod.ext e f.symm))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) ht
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) hp

/-- Two arbitrary compact connected sets in the closed half-plane
with alternating contacts on its edge intersect. -/
theorem alternating {X Y : Set (ℝ × ℝ)} {a b c d : ℝ}
    (kx : IsCompact X) (nx : IsConnected X) (ky : IsCompact Y) (ny : IsConnected Y)
    (hx : ∀ p ∈ X, 0 ≤ p.2) (hy : ∀ p ∈ Y, 0 ≤ p.2)
    (xa : (a,0) ∈ X) (xc : (c,0) ∈ X) (yb : (b,0) ∈ Y) (yd : (d,0) ∈ Y)
    (ab : a < b) (bc : b < c) (cd : c < d) : (X ∩ Y).Nonempty := by
  by_contra miss
  haveI : CompactSpace X := isCompact_iff_compactSpace.mp kx
  haveI : ConnectedSpace X := isConnected_iff_connectedSpace.mp nx
  haveI : CompactSpace Y := isCompact_iff_compactSpace.mp ky
  haveI : ConnectedSpace Y := isConnected_iff_connectedSpace.mp ny
  have pos (x : X) {v : ℝ} (e : (v,0) ∈ Y) : 0 < level v x.val :=
    pos_of_away (hx _ x.property) (fun h => miss ⟨_,h ▸ x.property,e⟩)
  have bd := bc.trans cd
  let f := fun p : X × Y => level b p.2.val * level d p.1.val -
    level d p.2.val * level b p.1.val
  have cf : Continuous f := by unfold f level; fun_prop
  obtain ⟨S,_,ns,zero,full⟩ := Exchange.continuum_projection f cf ⟨_,yb⟩ ⟨_,yd⟩
    (fun x => by
      have eq : level b (b,0) = 0 := by simp [level]
      simp only [f,eq,zero_mul,zero_sub,neg_lt_zero]
      exact mul_pos (pos_of_away le_rfl (fun e => bd.ne (congrArg Prod.fst e))) (pos x yb))
    (fun x => by
      have eq : level d (d,0) = 0 := by simp [level]
      simp only [f,eq,zero_mul,sub_zero]
      exact mul_pos (pos_of_away le_rfl (fun e => bd.ne' (congrArg Prod.fst e))) (pos x yd))
  let g := fun p : X × Y => level b p.2.val - level b p.1.val
  have cg : Continuous g := by unfold g level; fun_prop
  have edge {u : ℝ} (hu : (u,0) ∈ X) {y : Y} (h : (⟨_,hu⟩,y) ∈ S) :
      (d-u) * g (⟨_,hu⟩,y) = (u-b) * level u y.val := by
    have eq := zero _ h
    change level b y.val * level d (u,0) - level d y.val * level b (u,0) = 0 at eq
    rw [level_identity] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_pos.mpr bd).ne')
  obtain ⟨y,ay⟩ := full ⟨_,xa⟩
  obtain ⟨z,cz⟩ := full ⟨_,xc⟩
  have lo : g (⟨_,xa⟩,y) ≤ 0 := by
    by_contra! h
    have eq := edge xa ay
    have h₁ := mul_pos (sub_pos.mpr (ab.trans bd)) h
    rw [eq] at h₁
    have h₂ : 0 ≤ level a y.val := add_nonneg (sq_nonneg _) (hy _ y.property)
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ab.le) h₂)) h₁
  have hi : 0 ≤ g (⟨_,xc⟩,z) := by
    by_contra! h
    have eq := edge xc cz
    have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr cd) h
    rw [eq] at h₁
    have h₂ : 0 ≤ level c z.val := add_nonneg (sq_nonneg _) (hy _ z.property)
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr bc.le) h₂)) h₁
  obtain ⟨⟨p,q⟩,hpq,eq⟩ := ns.isPreconnected.intermediate_value ay cz cg.continuousOn
    (show (0:ℝ) ∈ Icc (g (⟨_,xa⟩,y)) (g (⟨_,xc⟩,z)) from ⟨lo,hi⟩)
  have eb : level b q.val = level b p.val := sub_eq_zero.mp eq
  have ed : level d q.val = level d p.val := by
    have e : level b q.val * level d p.val = level d q.val * level b p.val :=
      sub_eq_zero.mp (zero _ hpq)
    rw [eb,mul_comm] at e
    exact (mul_right_cancel₀ (pos p yb).ne' e).symm
  have m : q.val.1 = p.val.1 := by
    have e : (d-b)*(q.val.1-p.val.1) = 0 := by
      unfold level at eb ed
      linarith only [eb,ed]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_pos.mpr bd).ne')
  unfold level at eb
  rw [m] at eb
  have same : q.val = p.val := Prod.ext m (add_left_cancel eb)
  exact miss ⟨_,p.property,same ▸ q.property⟩

/-- Alternation without fixing which endpoint of each pair is first. -/
def AlternatingOrder (a c b d : ℝ) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (a < d ∧ d < c ∧ c < b) ∨
  (c < b ∧ b < a ∧ a < d) ∨ (c < d ∧ d < a ∧ a < b) ∨
  (b < a ∧ a < d ∧ d < c) ∨ (b < c ∧ c < d ∧ d < a) ∨
  (d < a ∧ a < b ∧ b < c) ∨ (d < c ∧ c < b ∧ b < a)

/-- Two opposite starting orders force alternation in at least one
projection when the remote lower endpoints are distinct. -/
theorem alternating_of_switch {l u rd ed ef rf t w : ℝ}
    (hd : l < rd ∧ rd < ed ∧ ed < u)
    (hf : l < ef ∧ ef < rf ∧ rf < u)
    (ht : t < l ∨ u < t) (hw : w < l ∨ u < w) (ne : t ≠ w) :
    AlternatingOrder rd t ed w ∨ AlternatingOrder rf t ef w := by
  rcases hd with ⟨ldr,rde,edu⟩
  rcases hf with ⟨lfe,efr,rfu⟩
  rcases ht with tl|ut <;> rcases hw with wl|uw
  · rcases lt_or_gt_of_ne ne with tw|wt
    · have h : t < w ∧ w < rd ∧ rd < ed := ⟨tw,wl.trans ldr,rde⟩
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · have h : w < t ∧ t < ef ∧ ef < rf := ⟨wt,tl.trans lfe,efr⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  · have h : t < ef ∧ ef < rf ∧ rf < w := ⟨tl.trans lfe,efr,rfu.trans uw⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have h : w < rd ∧ rd < ed ∧ ed < t := ⟨wl.trans ldr,rde,edu.trans ut⟩
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · rcases lt_or_gt_of_ne ne with tw|wt
    · have h : rd < ed ∧ ed < t ∧ t < w := ⟨rde,edu.trans ut,tw⟩
      exact Or.inl (Or.inl h)
    · have h : ef < rf ∧ rf < w ∧ w < t := ⟨efr,rfu.trans uw,wt⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem alternating_unordered {X Y : Set (ℝ × ℝ)} {a c b d : ℝ}
    (kx : IsCompact X) (nx : IsConnected X) (ky : IsCompact Y) (ny : IsConnected Y)
    (hx : ∀ p ∈ X, 0 ≤ p.2) (hy : ∀ p ∈ Y, 0 ≤ p.2)
    (xa : (a,0) ∈ X) (xc : (c,0) ∈ X) (yb : (b,0) ∈ Y) (yd : (d,0) ∈ Y)
    (order : AlternatingOrder a c b d) : (X ∩ Y).Nonempty := by
  rcases order with o|o|o|o|o|o|o|o
  · exact alternating kx nx ky ny hx hy xa xc yb yd o.1 o.2.1 o.2.2
  · exact alternating kx nx ky ny hx hy xa xc yd yb o.1 o.2.1 o.2.2
  · exact alternating kx nx ky ny hx hy xc xa yb yd o.1 o.2.1 o.2.2
  · exact alternating kx nx ky ny hx hy xc xa yd yb o.1 o.2.1 o.2.2
  · rw [inter_comm]
    exact alternating ky ny kx nx hy hx yb yd xa xc o.1 o.2.1 o.2.2
  · rw [inter_comm]
    exact alternating ky ny kx nx hy hx yb yd xc xa o.1 o.2.1 o.2.2
  · rw [inter_comm]
    exact alternating ky ny kx nx hy hx yd yb xa xc o.1 o.2.1 o.2.2
  · rw [inter_comm]
    exact alternating ky ny kx nx hy hx yd yb xc xa o.1 o.2.1 o.2.2

/-- Injectively flatten the strip into the half-plane. The bottom
maps to the positive axis and the top to the negative axis. -/
def stripMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp p.1 * (1-2*p.2), Real.exp p.1 * (1 - |1-2*p.2|))

theorem stripMap_continuous : Continuous stripMap := by
  unfold stripMap
  fun_prop

theorem stripMap_nonneg {p : ℝ × ℝ} (hp : p.2 ∈ Icc (0:ℝ) 1) :
    0 ≤ (stripMap p).2 := by
  apply mul_nonneg (Real.exp_pos _).le
  apply sub_nonneg.mpr
  exact abs_le.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩

theorem stripMap_scale (p : ℝ × ℝ) :
    |(stripMap p).1| + (stripMap p).2 = Real.exp p.1 := by
  simp only [stripMap,abs_mul,abs_of_pos (Real.exp_pos p.1)]
  ring

theorem stripMap_injective : Function.Injective stripMap := by
  intro p q h
  have e : Real.exp p.1 = Real.exp q.1 := by
    rw [← stripMap_scale p, ← stripMap_scale q, h]
  have ex : p.1 = q.1 := Real.exp_injective e
  have eq := congrArg Prod.fst h
  change Real.exp p.1 * (1-2*p.2) = Real.exp q.1 * (1-2*q.2) at eq
  rw [← e] at eq
  have r := mul_left_cancel₀ (Real.exp_pos p.1).ne' eq
  exact Prod.ext ex (by linarith)

theorem stripMap_lower (x : ℝ) :
    stripMap (x,0) = (Real.exp x,0) := by
  norm_num [stripMap]

theorem stripMap_upper (x : ℝ) :
    stripMap (x,1) = (-Real.exp x,0) := by
  norm_num [stripMap]

/-- Three bottom contacts and one top contact in alternating order
force an intersection of the compact connected sets. -/
theorem strip_alternating {X Y : Set (ℝ × ℝ)} {a b c t : ℝ}
    (kx : IsCompact X) (nx : IsConnected X) (ky : IsCompact Y) (ny : IsConnected Y)
    (hx : ∀ p ∈ X, p.2 ∈ Icc (0:ℝ) 1)
    (hy : ∀ p ∈ Y, p.2 ∈ Icc (0:ℝ) 1)
    (xa : (a,0) ∈ X) (xc : (c,0) ∈ X) (yb : (b,0) ∈ Y) (yt : (t,1) ∈ Y)
    (ab : a < b) (bc : b < c) : (X ∩ Y).Nonempty := by
  let U := stripMap '' X
  let V := stripMap '' Y
  have ku : IsCompact U := kx.image stripMap_continuous
  have kv : IsCompact V := ky.image stripMap_continuous
  have nu : IsConnected U := nx.image _ stripMap_continuous.continuousOn
  have nv : IsConnected V := ny.image _ stripMap_continuous.continuousOn
  have hu : ∀ p ∈ U, 0 ≤ p.2 := by
    rintro p ⟨q,hq,rfl⟩
    exact stripMap_nonneg (hx q hq)
  have hv : ∀ p ∈ V, 0 ≤ p.2 := by
    rintro p ⟨q,hq,rfl⟩
    exact stripMap_nonneg (hy q hq)
  have ea : (Real.exp a,0) ∈ U := ⟨_,xa,stripMap_lower a⟩
  have ec : (Real.exp c,0) ∈ U := ⟨_,xc,stripMap_lower c⟩
  have eb : (Real.exp b,0) ∈ V := ⟨_,yb,stripMap_lower b⟩
  have et : (-Real.exp t,0) ∈ V := ⟨_,yt,stripMap_upper t⟩
  have left : -Real.exp t < Real.exp a :=
    (neg_lt_zero.mpr (Real.exp_pos t)).trans (Real.exp_pos a)
  obtain ⟨w,hwv,hwu⟩ := alternating kv nv ku nu hv hu et eb ea ec left
    (Real.exp_lt_exp.mpr ab) (Real.exp_lt_exp.mpr bc)
  rcases hwv with ⟨v,hv',rfl⟩
  rcases hwu with ⟨u,hu',eq⟩
  have same : u = v := stripMap_injective eq
  exact ⟨v,same ▸ hu',hv'⟩

/-- A barrier whose endpoints alternate with the starting attachment
and the foot of the probe forces a smaller gap on the same vertical. -/
theorem smaller_gap {X Y : Set (ℝ × ℝ)} {a b x d r : ℝ}
    (kx : IsCompact X) (nx : IsConnected X) (ky : IsCompact Y) (ny : IsConnected Y)
    (hx : ∀ p ∈ X, 0 ≤ p.2) (hy : ∀ p ∈ Y, 0 ≤ p.2)
    (xa : (a,0) ∈ X) (xr : (x,r) ∈ X) (yb : (b,0) ∈ Y) (yd : (d,0) ∈ Y)
    (order : (a < b ∧ b < x ∧ x < d) ∨ (b < a ∧ a < d ∧ d < x))
    (away : Disjoint X Y) (foot : (x,0) ∉ Y) :
    ∃ t ∈ Ioo 0 r, (x,t) ∈ Y := by
  let seg := (fun t : ℝ => (x,t)) '' Icc 0 r
  have h : 0 ≤ r := hx _ xr
  have cr : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  have tip : (x,r) ∈ seg := ⟨r,right_mem_Icc.mpr h,rfl⟩
  have base : (x,0) ∈ X ∪ seg := Or.inr ⟨0,left_mem_Icc.mpr h,rfl⟩
  have k : IsCompact (X ∪ seg) := kx.union (isCompact_Icc.image cr)
  have n : IsConnected (X ∪ seg) :=
    nx.union ⟨_,xr,tip⟩ ((isConnected_Icc h).image _ cr.continuousOn)
  have pos : ∀ p ∈ X ∪ seg, 0 ≤ p.2 := by
    rintro p (hp|⟨t,ht,rfl⟩)
    · exact hx _ hp
    exact ht.1
  have both : ((X ∪ seg) ∩ Y).Nonempty := by
    rcases order with ⟨ab,bx,xd⟩|⟨ba,ad,dx⟩
    · exact alternating k n ky ny pos hy (Or.inl xa) base yb yd ab bx xd
    rw [inter_comm]
    exact alternating ky ny k n hy pos yb yd (Or.inl xa) base ba ad dx
  obtain ⟨p,hp,py⟩ := both
  rcases hp with e|⟨t,ht,rfl⟩
  · exact False.elim (disjoint_left.mp away e py)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,py⟩
  · rintro rfl
    exact foot py
  rintro rfl
  exact disjoint_left.mp away xr py

/-- Mutual strict improvements give a common limiting gap. A lower
bound is needed on just one set, and only at the chosen observer. -/
theorem common_gap {L D : Set ℝ} (start : L.Nonempty ∨ D.Nonempty)
    (l : L ⊆ Ioo 0 1) (d : D ⊆ Ioo 0 1)
    (ld : ∀ r ∈ L, ∃ t ∈ D, t < r) (dl : ∀ r ∈ D, ∃ t ∈ L, t < r)
    (safe : 0 ∉ closure L ∨ 0 ∉ closure D) :
    ∃ t ∈ Ioo (0:ℝ) 1, t ∈ closure L ∧ t ∈ closure D := by
  have nl : L.Nonempty := by
    rcases start with h|⟨r,hr⟩
    · exact h
    obtain ⟨t,ht,_⟩ := dl _ hr
    exact ⟨_,ht⟩
  obtain ⟨r,hr⟩ := nl
  obtain ⟨u,hu,_⟩ := ld _ hr
  have nd : D.Nonempty := ⟨u,hu⟩
  have bl : BddBelow L := ⟨0,fun _ h => (l h).1.le⟩
  have bd : BddBelow D := ⟨0,fun _ h => (d h).1.le⟩
  have eq : sInf L = sInf D := by
    apply le_antisymm
    · apply le_csInf nd
      intro x hx
      obtain ⟨t,ht,tx⟩ := dl _ hx
      exact (csInf_le bl ht).trans tx.le
    apply le_csInf (show L.Nonempty from ⟨r,hr⟩)
    intro x hx
    obtain ⟨t,ht,tx⟩ := ld _ hx
    exact (csInf_le bd ht).trans tx.le
  have cl : sInf L ∈ closure L := csInf_mem_closure ⟨_,hr⟩ bl
  have cd : sInf L ∈ closure D := eq.symm ▸ csInf_mem_closure nd bd
  refine ⟨sInf L,⟨?_,(csInf_le bl hr).trans_lt (l hr).2⟩,cl,cd⟩
  apply lt_of_le_of_ne (le_csInf ⟨_,hr⟩ (fun _ h => (l h).1.le))
  intro e
  rw [← e] at cl cd
  exact safe.elim (fun h => h cl) (fun h => h cd)

/-- U,V parameterize the two ends of the same side by its parameter
gap. One is constant. The two types of third corner need only hold on
their own sets of gaps, which need not be closed. -/
theorem contact {L D : Set ℝ} {Γ : Set ℂ} (closed : IsClosed Γ)
    {U V : ℝ → ℂ} (cu : Continuous U) (cv : Continuous V)
    (pair : ∀ t ∈ Ioo (0:ℝ) 1, U t ∈ Γ ∧ V t ∈ Γ ∧ U t ≠ V t)
    (left : ∀ t ∈ L, V t + Complex.I * (U t - V t) ∈ Γ)
    (right : ∀ t ∈ D, U t + Complex.I * (U t - V t) ∈ Γ)
    (start : L.Nonempty ∨ D.Nonempty) (l : L ⊆ Ioo 0 1) (d : D ⊆ Ioo 0 1)
    (ld : ∀ r ∈ L, ∃ t ∈ D, t < r) (dl : ∀ r ∈ D, ∃ t ∈ L, t < r)
    (safe : 0 ∉ closure L ∨ 0 ∉ closure D) :
    ∃ p w : ℂ, w ≠ 0 ∧ p ∈ Γ ∧ p+w ∈ Γ ∧
      p+w+Complex.I*w ∈ Γ ∧ p+Complex.I*w ∈ Γ := by
  obtain ⟨t,ht,cl,cd⟩ := common_gap start l d ld dl safe
  obtain ⟨hu,hv,ne⟩ := pair t ht
  have a : V t + Complex.I * (U t - V t) ∈ Γ :=
    closure_minimal (t := (fun x => V x + Complex.I * (U x - V x)) ⁻¹' Γ)
      (fun x h => left x h) (closed.preimage (by fun_prop)) cl
  have b : U t + Complex.I * (U t - V t) ∈ Γ :=
    closure_minimal (t := (fun x => U x + Complex.I * (U x - V x)) ⁻¹' Γ)
      (fun x h => right x h) (closed.preimage (by fun_prop)) cd
  refine ⟨V t,U t - V t,sub_ne_zero.mpr ne,hv,?_,?_,a⟩
  · simpa using hu
  simpa using b

/-- Complementary third corners on a common ordered side give a
positive square, without taking a limit. -/
theorem complementary_side {Γ : Set ℂ} {U V : ℂ}
    (hu : U ∈ Γ) (hv : V ∈ Γ) (ne : U ≠ V)
    (he : U + Complex.I*(U-V) ∈ Γ)
    (hr : V + Complex.I*(U-V) ∈ Γ) :
    ∃ p w : ℂ, w ≠ 0 ∧ p ∈ Γ ∧ p+w ∈ Γ ∧
      p+w+Complex.I*w ∈ Γ ∧ p+Complex.I*w ∈ Γ := by
  refine ⟨V,U-V,sub_ne_zero.mpr ne,hv,?_,?_,hr⟩
  · simpa using hu
  simpa using he

end SquarePeg.ReturnSides
end
