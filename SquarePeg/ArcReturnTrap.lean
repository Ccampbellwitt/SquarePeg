import SquarePeg.ArcReturnInteriorCover

/-!
At a selected short chord the missing corner can be perturbed to a
starting point for which every connected route to an interior core
has to violate a fixed distance bound. Angles are in radians.
-/
noncomputable section
namespace SquarePeg.ArcReturn
open Real Set AlignedIncidence
open scoped unitInterval Topology

def barrier : ℝ := 2*π*(1/8) + π

theorem barrier_exp :
    (Circle.exp barrier : ℂ) = -(Circle.exp (2*π*(1/8)) : ℂ) := by
  rw [barrier,Circle.exp_add,Circle.coe_mul,Circle.coe_exp π,Complex.exp_pi_mul_I,
    mul_neg_one]

theorem barrier_ne : Circle.exp barrier ≠ Circle.exp (2*π*(1/8)) := by
  intro e
  have a := barrier_exp
  rw [e] at a
  exact (Circle.coe_ne_zero _) (by linear_combination (1/2 : ℂ)*a)

private theorem root_factor :
    (↑(√2:ℝ):ℂ) * (Circle.exp (2*π*(1/8)) : ℂ) = 1 + Complex.I := by
  have h := SidePasting.bearing_F (U := (0:ℂ)) (V := 1) (F := 1 + Complex.I)
    zero_ne_one (by ring)
  have b : bearing (1:ℂ) = 1 := by simp [bearing]
  rw [sub_zero,sub_zero,b,div_one] at h
  have e := Exchange.radial Encounter.P
  rw [Encounter.P_norm, Encounter.P,h] at e
  exact e

theorem barrier_radial {U V Z : ℂ}
    (hit : bearing (Z-V) / bearing (Z-U) = Circle.exp barrier) :
    fourth U V - Z =
      (((‖Z-U‖ + √2*‖Z-V‖ : ℝ) : ℂ)*Complex.I)*(bearing (Z-U):ℂ) := by
  have m := congrArg (fun w : Circle => (w:ℂ)) ((div_eq_iff_eq_mul).mp hit)
  simp only [Circle.coe_mul,barrier_exp] at m
  have a := Exchange.radial (Z-V)
  rw [m] at a
  have b := Exchange.radial (Z-U)
  have f := root_factor
  have v : (1+Complex.I)*(Z-V) =
      -((√2*‖Z-V‖:ℝ):ℂ)*Complex.I*(bearing (Z-U):ℂ) := by
    nth_rw 1 [← a]
    rw [Complex.ofReal_mul]
    have h : (1+Complex.I)*(Circle.exp (2*π*(1/8)):ℂ) = (↑(√2:ℝ):ℂ)*Complex.I := by
      have r := congrArg (fun z : ℝ => (z:ℂ)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
      push_cast at r
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity : (√2:ℝ) ≠ 0))
      linear_combination (1+Complex.I)*f - Complex.I*r + Complex.I_mul_I
    linear_combination -(↑‖Z-V‖:ℂ)*(bearing (Z-U):ℂ)*h
  unfold fourth
  rw [Complex.ofReal_add]
  linear_combination -v - Complex.I*b

theorem barrier_bound {U V Z : ℂ} {e : ℝ} (ep : 0 < e)
    (n : Z ≠ U) (hit : bearing (Z-V) / bearing (Z-U) = Circle.exp barrier) :
    (1 + √2)*min ‖Z-U‖ ‖Z-V‖ <
      ‖fourth U V + (e:ℂ)*(fourth U V-U) - Z‖ := by
  let s := ‖Z-U‖ + √2 * ‖Z-V‖
  have sp : 0 < s := add_pos_of_pos_of_nonneg
    (norm_pos_iff.mpr (sub_ne_zero.mpr n)) (by positivity)
  have le : (1 + √2)*min ‖Z-U‖ ‖Z-V‖ ≤ s := by
    rw [add_mul,one_mul]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have iden : fourth U V + (e:ℂ)*(fourth U V-U) - Z =
      ((↑(e*‖Z-U‖):ℂ) + (↑((1+e)*s):ℂ)*Complex.I)*(bearing (Z-U):ℂ) := by
    have f := barrier_radial hit
    unfold s
    push_cast at *
    linear_combination (1+(e:ℂ))*f - (e:ℂ)*Exchange.radial (Z-U)
  rw [iden,norm_mul,Circle.norm_coe,mul_one]
  refine le.trans_lt (lt_of_lt_of_le ?_ (Complex.im_le_norm _))
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,
    Complex.ofReal_re,Complex.I_re,zero_add,mul_one,zero_mul,add_zero]
  nlinarith

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def Inside (ρ : ℂ → ℝ) := {Z : ℂ | 0 < ρ Z}
def push (U Q : ℂ) (e : ℝ) := Q + (e:ℂ)*(Q-U)
def Straddles (a b : ℝ) : Prop :=
  a < barrier ∧ barrier < b ∨ b < barrier ∧ barrier < a

theorem straddles_open (b : ℝ) : IsOpen {a | Straddles a b} := by
  have t : IsOpen {a : ℝ | a < barrier ∧ barrier < b} :=
    isOpen_lt continuous_id continuous_const |>.inter isOpen_const
  have s : IsOpen {a : ℝ | b < barrier ∧ barrier < a} :=
    isOpen_const.inter (isOpen_lt continuous_const continuous_id)
  exact t.union s

theorem turn_inside (c : Continuous γ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (z : Circle) (h : ℝ) :
    ContinuousOn (fun P => turn γ z P h) (Inside ρ) := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact turn_c c continuous_const continuous_subtype_val continuous_const
    (fun p e => (show 0 < ρ p.val from p.property).ne' ((bd _).mpr e))

theorem perturb (c : Continuous γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) {z : Circle} {h : ℝ} {Q : ℂ}
    (ip : 0 < ρ Q) {b : ℝ} (split : Straddles (turn γ z Q h) b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ 0 < ρ (push (γ z) Q e) ∧
      Straddles (turn γ z (push (γ z) Q e) h) b := by
  have op : IsOpen (Inside ρ) := isOpen_lt continuous_const cr
  have q : Q ∈ Inside ρ := ip
  have cm : Continuous (push (γ z) Q) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have ct := (turn_inside c bd z h).continuousAt (op.mem_nhds q)
  have cx : ContinuousAt (push (γ z) Q) 0 := cm.continuousAt
  have eq : push (γ z) Q 0 = Q := by simp [push]
  have cx' : Filter.Tendsto (push (γ z) Q) (𝓝[>] (0:ℝ)) (𝓝 Q) := by
    have t := cx.continuousWithinAt (s := Ioi 0)
    unfold ContinuousWithinAt at t
    rwa [eq] at t
  have E := (cx'.eventually (op.eventually_mem q)).and
    ((ct.tendsto.comp cx').eventually ((straddles_open b).eventually_mem split))
  exact (Filter.Eventually.and (self_mem_nhdsWithin :
    ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioi (0:ℝ)) E)

/-- The same obstruction point P works against every connected set from
P to the chosen core point O. No regularity of the connecting set is used. -/
def Blocked (ρ : ℂ → ℝ) (U V O : ℂ) : Prop :=
  ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧
    let P := push U (fourth U V) e
    0 < ρ P ∧ ∀ C : Set ℂ, IsPreconnected C → C ⊆ Inside ρ → P ∈ C → O ∈ C →
      ∃ Z ∈ C, (1 + √2)*min ‖Z-U‖ ‖Z-V‖ < ‖P-Z‖ ∧
        bearing (Z-V) / bearing (Z-U) = Circle.exp barrier

theorem blocked_of_turn (c : Continuous γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) {z : Circle} {h : ℝ} {O : ℂ}
    (iq : 0 < ρ (fourth (γ z) (γ (rot z h))))
    (split : Straddles (turn γ z (fourth (γ z) (γ (rot z h))) h) (turn γ z O h)) :
    Blocked ρ (γ z) (γ (rot z h)) O := by
  unfold Blocked
  filter_upwards [perturb c cr bd iq split] with e ev
  obtain ⟨ep,ip,st⟩ := ev
  refine ⟨ep,ip,?_⟩
  intro C con sub hp ho
  have ct := (turn_inside c bd z h).mono sub
  obtain ⟨Z,hz,eq⟩ : barrier ∈ (fun P => turn γ z P h) '' C := by
    rcases st with h1|h1
    · exact con.intermediate_value hp ho ct ⟨h1.1.le,h1.2.le⟩
    exact con.intermediate_value ho hp ct ⟨h1.1.le,h1.2.le⟩
  have ne : Z ∉ range γ := fun m => (show 0 < ρ Z from sub hz).ne' ((bd _).mpr m)
  have hit := (turn_exp (z := z) c ne h).symm.trans (congrArg Circle.exp eq)
  exact ⟨Z,hz,barrier_bound ep (fun f => ne ⟨_,f.symm⟩) hit,hit⟩

/-- Three strict interior hits in order, without monotonicity. -/
private theorem three_hits {f : ℝ → ℝ} (cf : Continuous f) {a b : ℝ} (ab : a ≤ b)
    (ha : f a < 3*π/4) (hb : barrier < f b) :
    ∃ s t u : ℝ, a < s ∧ s < t ∧ t < u ∧ u < b ∧
      f s = 3*π/4 ∧ f t = π ∧ f u = barrier := by
  have e : 3*π/4 < π := by linarith [Real.pi_pos]
  have g : π < barrier := by unfold barrier; linarith [Real.pi_pos]
  obtain ⟨t,ht,ft⟩ := intermediate_value_Icc ab cf.continuousOn
    (show π ∈ Icc (f a) (f b) from ⟨(ha.trans e).le,(g.trans hb).le⟩)
  obtain ⟨s,hs,fs⟩ := intermediate_value_Icc ht.1 cf.continuousOn
    (show 3*π/4 ∈ Icc (f a) (f t) from ⟨ha.le,ft.symm ▸ e.le⟩)
  obtain ⟨u,hu,fu⟩ := intermediate_value_Icc ht.2 cf.continuousOn
    (show barrier ∈ Icc (f t) (f b) from ⟨ft.symm ▸ g.le,hb.le⟩)
  refine ⟨s,t,u,lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_,
    lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_,fs,ft,fu⟩
  · intro m; rw [m,fs] at ha; exact lt_irrefl _ ha
  · intro m; rw [m,ft] at fs; exact e.ne fs.symm
  · intro m; rw [m,fu] at ft; exact g.ne ft.symm
  intro m; rw [← m,fu] at hb; exact lt_irrefl _ hb

/-- The three rays from the genuine corners through the missing one are
hit, in positive boundary order, on a single prescribed open arc. -/
def OrderedThree (γ : Circle → ℂ) (z : Circle) (h a b : ℝ) : Prop :=
  let U := γ z
  let V := γ (rot z h)
  let Y := third U V
  let Q := fourth U V
  ∃ s t u : ℝ, a < s ∧ s < t ∧ t < u ∧ u < b ∧
    (∃ k : ℝ, 1 < k ∧ γ (rot z s) = Y + (k:ℂ)*(Q-Y)) ∧
    (∃ q : ℝ, 1 < q ∧ γ (rot z t) = U + (q:ℂ)*(Q-U)) ∧
    (∃ p : ℝ, 1 < p ∧ γ (rot z u) = V + (p:ℂ)*(Q-V))

theorem three_rays (c : Continuous γ) {z : Circle} {h a b : ℝ} {Q : ℂ}
    (ne : Q ∉ range γ) (e : Q = fourth (γ z) (γ (rot z h)))
    (y : third (γ z) (γ (rot z h)) ∈ range γ)
    (ab : a ≤ b) (lo : turn γ z Q a < 3*π/4) (hi : barrier < turn γ z Q b) :
    OrderedThree γ z h a b := by
  have cf : Continuous (turn γ z Q) :=
    turn_c c continuous_const continuous_const continuous_id (fun _ => ne)
  obtain ⟨s,t,u,as',st,tu,ub,fs,ft,fu⟩ := three_hits cf ab lo hi
  let U := γ z
  let V := γ (rot z h)
  let Y := third U V
  have ny : Q ≠ Y := fun m => ne (m.symm ▸ y)
  have nu : Q ≠ U := fun m => ne ⟨_,m.symm⟩
  have nv : Q ≠ V := fun m => ne ⟨_,m.symm⟩
  have yr : bearing (Q-Y) / bearing (Q-U) = Circle.exp (-(2*π*(1/8))) := by
    rw [Circle.exp_neg,← end_angle (z := z) (h := h) c e ne, turn_exp c ne,inv_div]
    have iden : Q-U = (Q-Y) + Complex.I*((Q-Y)-0) := by
      rw [e]; unfold Y third U V fourth; ring
    have f := SidePasting.bearing_F (U := (0:ℂ)) (V := Q-Y)
      (show 0 ≠ Q-Y from (sub_ne_zero.mpr ny).symm) iden
    rw [sub_zero,sub_zero] at f
    have j := (turn_exp (z := z) c ne h).symm.trans (end_angle c e ne)
    change bearing (Q - V) / bearing (Q - U) = _ at j
    exact (inv_div _ _).symm.trans ((congrArg Inv.inv (f.trans j.symm)).trans (inv_div _ _))
  have vr := (turn_exp (z := z) c ne h).symm.trans (end_angle c e ne)
  refine ⟨s,t,u,as',st,tu,ub,?_,?_,?_⟩
  · rw [← e]
    apply beyond ny (fun m => ne ⟨_,m.symm⟩)
    rw [← div_div_div_cancel_right _ _ (bearing (Q-U)),yr,
      ← turn_exp c ne,fs,← Circle.exp_sub]
    congr 1
    ring
  · rw [← e]
    apply beyond nu (fun m => ne ⟨_,m.symm⟩)
    exact (turn_exp (z := z) c ne t).symm.trans (congrArg Circle.exp ft)
  rw [← e]
  apply beyond nv (fun m => ne ⟨_,m.symm⟩)
  rw [← div_div_div_cancel_right _ _ (bearing (Q-γ z)),vr,
    ← turn_exp c ne,fu,← Circle.exp_sub]
  congr 1
  unfold barrier
  ring

/-- A wide gap band forces a blocked pair at one of its two ends.
The end gaps need not be symmetric. -/
theorem band_block (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {O : ℂ} {l r : ℝ} (lp : 0 < l) (lh : l ≤ 1/2) (rh : 1/2 ≤ r) (rp : r < 1)
    (lo : ∀ z, turn γ z O l < barrier) (hi : ∀ z, barrier < turn γ z O r) :
    ∃ (h : ℝ) (z : Circle) (dir : Bool) (t : I × I),
      ((h = l ∧ OrderedThree γ z h 0 h) ∨ (h = r ∧ OrderedThree γ z h h 1)) ∧
      Returns γ ρ dir h z t ∧ Blocked ρ (γ z) (γ (rot z h)) O := by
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
  obtain ⟨z,t,ht⟩ := onto ⟨l,le_rfl,lr⟩
  obtain ⟨w,u,hu⟩ := onto ⟨r,lr,le_rfl⟩
  let left : S := ⟨_,ht⟩
  let right : S := ⟨_,hu⟩
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp con
  let h : S → ℝ := fun p => p.val.1.1.val
  let v : S → Circle := fun p => p.val.1.2
  let q := fun p : S => fourth (γ (v p)) (γ (rot (v p) (h p)))
  have cb : Continuous (fun p : S => p.val.1) := continuous_fst.comp continuous_subtype_val
  have cv : Continuous v := continuous_snd.comp cb
  have ch : Continuous h := continuous_subtype_val.comp (continuous_fst.comp cb)
  have cw := c.comp (rot_c cv ch)
  have cq : Continuous q := cw.add (continuous_const.mul (cw.sub (c.comp cv)))
  have ip (p : S) : 0 < ρ (q p) := (hits _ p.property).2.1
  have ne (p : S) : q p ∉ range γ := fun e => (ip p).ne' ((bd _).mpr e)
  let D := fun p => turn γ (v p) (q p) (h p)
  have ct : Continuous D := turn_c c cv cq ch ne
  have ex (p : S) : Circle.exp (D p) = Circle.exp (2*π*(1/8)) := end_angle c rfl (ne p)
  have eq : D right = D left :=
    sub_left_inj.mp (Transport.same_shift ct continuous_const ex right left)
  have neq : D left ≠ barrier := fun e => barrier_ne ((congrArg Circle.exp e.symm).trans (ex left))
  rcases lt_or_gt_of_ne neq with f|f
  · have low : D right < 3*π/4 := by
      rw [eq]
      obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (ex left)
      have kl : k ≤ 0 := by
        by_contra! bad
        have p : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        unfold barrier at f
        nlinarith [mul_le_mul_of_nonneg_right p Real.pi_pos.le,Real.pi_pos]
      have kn : (k:ℝ) ≤ 0 := by exact_mod_cast kl
      nlinarith [mul_nonpos_of_nonpos_of_nonneg kn Real.pi_pos.le,Real.pi_pos]
    refine ⟨r,w,dir,u,.inr ⟨rfl,?_⟩,hits _ hu,?_⟩
    · apply three_rays c (ne right) rfl (hits _ hu).1 rp.le low
      rw [pos _ (ip right)]
      unfold barrier
      linarith [Real.pi_pos]
    exact blocked_of_turn c cr bd (ip right) (.inl ⟨eq.trans_lt f,hi w⟩)
  refine ⟨l,z,dir,t,.inl ⟨rfl,?_⟩,hits _ ht,?_⟩
  · apply three_rays c (ne left) rfl (hits _ ht).1 lp.le _ f
    simp only [turn,mul_zero,Mirror.change_const]
    linarith [Real.pi_pos]
  exact blocked_of_turn c cr bd (ip left) (.inr ⟨lo z,f⟩)

def AtGap (γ : Circle → ℂ) (ρ : ℂ → ℝ) (O : ℂ) (h a b : ℝ) : Prop :=
  ∃ (z : Circle) (dir : Bool) (t : I × I), OrderedThree γ z h a b ∧ Returns γ ρ dir h z t ∧
    Blocked ρ (γ z) (γ (rot z h)) O

/-- One fixed choice of gap end works at every sufficiently small scale. -/
theorem blocked_all_small (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {O : ℂ} (io : 0 < ρ O) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ((∀ g ∈ Ioo (0:ℝ) δ, AtGap γ ρ O g 0 g) ∨
       (∀ g ∈ Ioo (0:ℝ) δ, AtGap γ ρ O (1-g) (1-g) 1)) := by
  let F := fun p : Circle × I => turn γ p.1 O p.2.val
  have cf : Continuous F := turn_c c continuous_fst continuous_const
    (continuous_subtype_val.comp continuous_snd) (fun _ e => io.ne' ((bd _).mpr e))
  obtain ⟨d,dp,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) (π/2) (by positivity)
  let δ := min d (1/2)
  have dh : δ ≤ 1/2 := min_le_right _ _
  refine ⟨δ,lt_min dp (by norm_num),dh,?_⟩
  by_cases all : ∀ g ∈ Ioo (0:ℝ) δ, AtGap γ ρ O g 0 g
  · exact .inl all
  right
  push_neg at all
  obtain ⟨l,hl,bad⟩ := all
  intro g hg
  have lh := hl.2.trans_le dh
  have gh := hg.2.trans_le dh
  have low (z) : turn γ z O l < barrier := by
    let a : I := ⟨l,hl.1.le,by linarith⟩
    have m : dist (z,a) (z,(0:I)) < d := by
      rw [Prod.dist_eq,dist_self,max_lt_iff]
      refine ⟨dp,?_⟩
      rw [Subtype.dist_eq,Real.dist_eq,show a.val = l from rfl,
        show (0:I).val = 0 from rfl,sub_zero,abs_of_pos hl.1]
      exact hl.2.trans_le (min_le_left _ _)
    have h := small m
    rw [Real.dist_eq,show F (z,0) = 0 by simp [F,turn,Mirror.change_const],
      sub_zero] at h
    change F (z,a) < barrier
    unfold barrier
    linarith [(abs_lt.mp h).2,Real.pi_pos]
  have high (z) : barrier < turn γ z O (1-g) := by
    let b : I := ⟨1-g,by linarith,by linarith [hg.1]⟩
    have m : dist (z,(1:I)) (z,b) < d := by
      rw [Prod.dist_eq,dist_self,max_lt_iff]
      refine ⟨dp,?_⟩
      rw [Subtype.dist_eq,Real.dist_eq,show b.val = 1-g from rfl,
        show (1:I).val = 1 from rfl,sub_sub_cancel,abs_of_pos hg.1]
      exact hg.2.trans_le (min_le_left _ _)
    have h := small m
    rw [Real.dist_eq,show F (z,1) = 2*π from pos _ io z] at h
    change barrier < F (z,b)
    unfold barrier
    linarith [(abs_lt.mp h).2,Real.pi_pos]
  obtain ⟨h,z,dir,t,e,r,b⟩ := band_block c inj cr pos bd miss wrap hl.1 lh.le
    (by linarith : 1/2 ≤ 1-g) (by linarith [hg.1]) low high
  rcases e with ⟨rfl,ord⟩|⟨rfl,ord⟩
  · exact (bad ⟨z,dir,t,ord,r,b⟩).elim
  exact ⟨z,dir,t,ord,r,b⟩

/-- Escape only requires a connected set, possibly different for each P.
The uniform factor includes equality. -/
def Access (γ : Circle → ℂ) (ρ : ℂ → ℝ) (O : ℂ) : Prop :=
  ∀ P ∈ Inside ρ, ∃ C : Set ℂ, IsPreconnected C ∧ C ⊆ Inside ρ ∧
    P ∈ C ∧ O ∈ C ∧ ∀ Z ∈ C, ∀ v : Circle, ‖P-Z‖ ≤ (1+√2)*‖Z - γ v‖

theorem square_of_access (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {O : ℂ} (io : 0 < ρ O) (access : Access γ ρ O) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨δ,d,_,gaps⟩ := blocked_all_small c inj cr pos bd miss (wrap miss) io
  have a : δ/2 ∈ Ioo (0:ℝ) δ := ⟨by linarith,by linarith⟩
  obtain ⟨h,_,_,z,dir,t,_,_,wall⟩ : ∃ h a b, AtGap γ ρ O h a b := by
    rcases gaps with f|f
    · exact ⟨_,_,_,f _ a⟩
    exact ⟨_,_,_,f _ a⟩
  obtain ⟨e,_,ip,block⟩ := (show Blocked ρ (γ z) (γ (rot z h)) O from wall) |>.exists
  obtain ⟨C,con,sub,hp,ho,bound⟩ := access _ ip
  obtain ⟨Z,hz,lt,_⟩ := block C con sub hp ho
  apply (not_le_of_gt lt)
  rcases le_total ‖Z - γ z‖ ‖Z - γ (rot z h)‖ with f|f
  · rw [min_eq_left f]; exact bound Z hz z
  rw [min_eq_right f]; exact bound Z hz (rot z h)

end SquarePeg.ArcReturn
