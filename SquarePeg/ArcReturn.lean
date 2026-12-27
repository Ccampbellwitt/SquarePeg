import SquarePeg.TransportUnit

/-!
A connected family of five genuine marks from a nonliftable side test.
Angles are in radians. The input on the interior is just winding one.
No UnitPair, chart lifts, smoothness or path selection is assumed.
-/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Mirror AlignedIncidence
open scoped unitInterval

def rot (z : Circle) (t : ℝ) : Circle := z * Circle.exp (2*π*t)

def turn (γ : Circle → ℂ) (z : Circle) (Q : ℂ) (h : ℝ) : ℝ :=
  change (fun t : I => Q - γ (rot z (t.val*h)))

def Positive (γ : Circle → ℂ) (ρ : ℂ → ℝ) : Prop :=
  ∀ Q, 0 < ρ Q → ∀ z, turn γ z Q 1 = 2*π

@[simp] theorem rot_zero (z : Circle) : rot z 0 = z := by simp [rot]

theorem rot_add (z : Circle) (h t : ℝ) : rot z (h+t) = rot (rot z h) t := by
  rw [rot,rot,rot,mul_add,Circle.exp_add,mul_assoc z]

theorem rot_c {X : Type*} [TopologicalSpace X] {z : X → Circle} {t : X → ℝ}
    (c : Continuous z) (d : Continuous t) : Continuous fun x => rot (z x) (t x) :=
  c.mul (Circle.exp.continuous.comp (continuous_const.mul d))

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {Q : ℂ} {z : Circle}

theorem turn_c {X : Type*} [TopologicalSpace X] {v : X → Circle} {q : X → ℂ} {h : X → ℝ}
    (c : Continuous γ) (cv : Continuous v) (cq : Continuous q) (ch : Continuous h)
    (ne : ∀ x, q x ∉ range γ) :
    Continuous fun x => turn γ (v x) (q x) (h x) := by
  apply change_cont (f := fun p : X × I => q p.1 - γ (rot (v p.1) (p.2.val*h p.1)))
  · exact (cq.comp continuous_fst).sub (c.comp (rot_c (cv.comp continuous_fst)
      ((continuous_subtype_val.comp continuous_snd).mul (ch.comp continuous_fst))))
  exact fun p => sub_ne_zero.mpr fun e => ne p.1 ⟨_,e.symm⟩

theorem turn_exp (c : Continuous γ) (ne : Q ∉ range γ) (h : ℝ) :
    Circle.exp (turn γ z Q h) = bearing (Q-γ (rot z h)) / bearing (Q-γ z) := by
  have clear : Mirror.Clear (fun t : I => Q - γ (rot z (t.val*h))) :=
    ⟨continuous_const.sub (c.comp (rot_c continuous_const
      (continuous_subtype_val.mul continuous_const))),
      fun _ => sub_ne_zero.mpr fun e => ne ⟨_,e.symm⟩⟩
  simpa [turn] using clear.exp

/-- The two arcs from the same initial mark differ by one full circuit. -/
theorem complement (c : Continuous γ) (pos : Positive γ ρ)
    (hq : 0 < ρ Q) (ne : Q ∉ range γ) (h : ℝ) :
    turn γ z Q (h-1) + 2*π = turn γ z Q h := by
  let f : I × I → ℂ := fun p =>
    Q - γ (rot z (p.1.val*(h-1) + p.2.val*p.1.val))
  have cf : Continuous f := by
    have a : Continuous (fun p : I × I => p.1.val) := continuous_subtype_val.comp continuous_fst
    have b : Continuous (fun p : I × I => p.2.val) := continuous_subtype_val.comp continuous_snd
    exact continuous_const.sub (c.comp (rot_c continuous_const
      ((a.mul continuous_const).add (b.mul a))))
  have e := rectangle cf (fun p => sub_ne_zero.mpr fun he => ne ⟨_,he.symm⟩)
  have top (x : I) : f (x,1) = Q - γ (rot z (x.val*h)) := by
    simp [f]; ring_nf
  have right (x : I) : f (1,x) = Q - γ (rot (rot z (h-1)) (x.val*1)) := by
    simp [f,rot_add]
  have left (x : I) : f (0,x) = Q - γ z := by simp [f]
  have bot (x : I) : f (x,0) = Q - γ (rot z (x.val*(h-1))) := by simp [f]
  simp only [top,right,left,bot,change_const,zero_add] at e
  rw [← pos Q hq (rot z (h-1))]
  exact e

def third (U V : ℂ) := U + Complex.I*(V-U)
def fourth (U V : ℂ) := V + Complex.I*(V-U)
def residual (ρ : ℂ → ℝ) (U V : ℂ) : ℂ :=
  (ρ (third U V) : ℂ) + (ρ (fourth U V) : ℂ) * Complex.I

def test (γ : Circle → ℂ) (ρ : ℂ → ℝ) (h : ℝ) (z : Circle) : Circle :=
  bearing (residual ρ (γ z) (γ (rot z h)))

def axis : Circle := Circle.exp (π / 2)

theorem axis_coe : (axis:ℂ) = Complex.I := by
  rw [axis,Circle.coe_exp,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]

theorem axis_ne : axis ≠ 1 := by
  intro e
  have h := axis_coe
  rw [e,Circle.coe_one] at h
  simpa using congrArg Complex.re h

theorem read_axis {U V : ℂ} (nz : residual ρ U V ≠ 0)
    (hit : bearing (residual ρ U V) = axis) :
    ρ (third U V) = 0 ∧ 0 < ρ (fourth U V) := by
  have e := Exchange.radial (residual ρ U V)
  rw [hit,axis_coe] at e
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp only [residual,Complex.mul_re,Complex.add_re,Complex.mul_im,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
    zero_mul,mul_one,zero_sub,neg_zero,add_zero,zero_add,sub_zero] at hr hi
  exact ⟨hr.symm,hi ▸ norm_pos_iff.mpr nz⟩

theorem end_angle (c : Continuous γ) {h : ℝ}
    (e : Q = fourth (γ z) (γ (rot z h))) (n : Q ∉ range γ) :
    Circle.exp (turn γ z Q h) = Circle.exp (2*π*(1/8)) := by
  let U := γ z
  let V := γ (rot z h)
  have w : 2*(Q-V) = (Q-U)+Complex.I*((Q-U)-0) := by
    change Q = V + Complex.I*(V-U) at e
    rw [e]
    linear_combination -(V-U) * Complex.I_mul_I
  rw [turn_exp c n]
  change bearing (Q-V) / bearing (Q-U) = _
  have t := SidePasting.bearing_F (U := (0:ℂ)) (V := Q-U)
    (show 0 ≠ Q-U from (sub_ne_zero.mpr (fun r => n ⟨z,r.symm⟩)).symm) w
  have twice : bearing (2*(Q-V)) = bearing (Q-V) := by
    unfold bearing
    simpa using congrArg Circle.exp (Complex.arg_real_mul (Q-V) (by norm_num : (0:ℝ) < 2))
  rwa [sub_zero,sub_zero,twice] at t

private theorem not_half : Circle.exp (2*π*(1/8)) ≠ Circle.exp π := by
  intro e
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp e
  have h : (m:ℝ) = -(3/8) := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    linarith
  have h1 : -1 < m := by exact_mod_cast (show (-1:ℝ) < m by linarith)
  have h2 : m < 0 := by exact_mod_cast (show (m:ℝ) < 0 by linarith)
  omega

/-- The sign on the chosen arc is fixed over the entire family. -/
theorem choose_arc {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {f : X → ℝ} (cf : Continuous f)
    (ex : ∀ x, Circle.exp (f x) = Circle.exp (2*π*(1/8))) :
    (∀ x, π < f x) ∨ (∀ x, f x < π) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have eq (y : X) : f y = f x :=
    sub_left_inj.mp (Transport.same_shift cf continuous_const ex y x)
  rcases lt_or_gt_of_ne (show f x ≠ π from fun e => not_half ((ex x).symm.trans
    (congrArg Circle.exp e))) with h|h
  · right; intro y; rwa [eq y]
  left; intro y; rwa [eq y]

theorem beyond {U W : ℂ}
    (n : Q ≠ U) (m : Q ≠ W)
    (hit : bearing (Q-W) / bearing (Q-U) = Circle.exp π) :
    ∃ q : ℝ, 1 < q ∧ W = U + (q:ℂ)*(Q - U) := by
  have b : (bearing (Q-W):ℂ) = -(bearing (Q-U):ℂ) := by
    replace hit := (div_eq_iff_eq_mul).mp hit
    rw [hit,Circle.coe_mul,Circle.coe_exp,Complex.exp_pi_mul_I,neg_one_mul]
  have k : 0 < ‖Q-U‖ := norm_pos_iff.mpr (sub_ne_zero.mpr n)
  have l : 0 < ‖Q-W‖ := norm_pos_iff.mpr (sub_ne_zero.mpr m)
  refine ⟨1+‖Q-W‖/‖Q-U‖,lt_add_of_pos_right _ (div_pos l k),?_⟩
  have a := Exchange.radial (Q-W)
  rw [b,mul_neg] at a
  have ratio : (↑(‖Q-W‖/‖Q-U‖):ℂ)*(Q-U) = W-Q := by
    rw [Complex.ofReal_div,div_mul_eq_mul_div,div_eq_iff (Complex.ofReal_ne_zero.mpr k.ne')]
    linear_combination -(‖Q-U‖:ℂ)*a - (‖Q-W‖:ℂ)*(Exchange.radial (Q-U))
  rw [Complex.ofReal_add,Complex.ofReal_one]
  linear_combination -ratio

/-- The shorter parameter gap is obtained by taking h near 0 in the
first case and h near 1 in the second case. -/
def span (direct : Bool) (h : ℝ) : ℝ := if direct then h else h-1

def Returns (γ : Circle → ℂ) (ρ : ℂ → ℝ) (direct : Bool)
    (h : ℝ) (z : Circle) (t : I × I) : Prop :=
  let U := γ z
  let V := γ (rot z h)
  let W := γ (rot z (t.1.val * span direct h))
  let L := γ (rot z (t.2.val * span direct h))
  third U V ∈ range γ ∧ 0 < ρ (fourth U V) ∧
  (∃ q : ℝ, 1 < q ∧ W = U + (q:ℂ)*(fourth U V - U)) ∧
  (∃ p : ℝ, 1 < p ∧ L = V + (p:ℂ)*(fourth U V - V))

variable {B : Type*} [MetricSpace B] [CompactSpace B] [ConnectedSpace B]

theorem span_end (dir : Bool) (h : ℝ) : rot z (span dir h) = rot z h := by
  cases dir
  · simp [span,rot,mul_sub,Circle.exp_sub,Circle.exp_two_pi]
  rfl

/-- Attach two marks on the same arc. Their targets have complementary
argument increments. Neither root needs a continuous single-valued selector. -/
theorem double_projection {F : B × I → ℝ} (c : Continuous F)
    {a b : I} (order : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    {w : ℝ} (lo : ∀ x, F (x,a) < w) (hi : ∀ x, w < F (x,b))
    (zero : ∀ x, F (x,0) = 0) :
    ∃ K : Set (B × I × I), IsCompact K ∧ IsConnected K ∧
      (∀ y ∈ K, F (y.1,y.2.1) = w ∧ F (y.1,y.2.2) - F (y.1,1) = -w) ∧
      ∀ x, ∃ t, (x,t) ∈ K := by
  obtain ⟨S,cs,con,root,onto⟩ := Exchange.continuum_projection
    (fun p => F p - w) (c.sub continuous_const) a b
    (fun x => sub_neg.mpr (lo x)) (fun x => sub_pos.mpr (hi x))
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp con
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  let G := fun p : S × I => F (p.1.val.1,p.2) - F (p.1.val.1,1) + w
  have cp : Continuous fun p : S × I => p.1.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have cg : Continuous G := ((c.comp (cp.prodMk continuous_snd)).sub
    (c.comp (cp.prodMk continuous_const))).add continuous_const
  have eq (x) : F (x,1) = F (x,a) + F (x,b) := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [zero]
  have first (x : S) : G (x,a) < 0 := by
    change F (x.val.1,a) - F (x.val.1,1) + w < 0
    linarith [hi x.val.1,eq x.val.1]
  have last (x : S) : 0 < G (x,b) := by
    change 0 < F (x.val.1,b) - F (x.val.1,1) + w
    linarith [lo x.val.1,eq x.val.1]
  obtain ⟨L,cl,cn,r,p⟩ := Exchange.continuum_projection G cg a b first last
  let j := fun y : S × I => (y.1.val.1,y.1.val.2,y.2)
  have cj : Continuous j := cp.prodMk
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨j '' L,cl.image cj,cn.image _ cj.continuousOn,?_,?_⟩
  · rintro _ ⟨⟨x,t⟩,ht,rfl⟩
    exact ⟨sub_eq_zero.mp (root _ x.property),eq_neg_of_add_eq_zero_left (r _ ht)⟩
  intro x
  obtain ⟨s,hs⟩ := onto x
  obtain ⟨t,ht⟩ := p ⟨(x,s),hs⟩
  exact ⟨(s,t),_,ht,rfl⟩

/-- A connected set of marked returns over a connected set of triangles. -/
theorem mark_family (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    {v : B → Circle} {h : B → ℝ} (cv : Continuous v) (ch : Continuous h)
    (hits : ∀ x, third (γ (v x)) (γ (rot (v x) (h x))) ∈ range γ)
    (inside : ∀ x, 0 < ρ (fourth (γ (v x)) (γ (rot (v x) (h x))))) :
    ∃ direct : Bool, ∃ K : Set (B × I × I), IsCompact K ∧ IsConnected K ∧
      (∀ y ∈ K, Returns γ ρ direct (h y.1) (v y.1) y.2) ∧
      ∀ x, ∃ t, (x,t) ∈ K := by
  let q := fun x => fourth (γ (v x)) (γ (rot (v x) (h x)))
  have cu := c.comp cv
  have cw := c.comp (rot_c cv ch)
  have cq : Continuous q := cw.add (continuous_const.mul (cw.sub cu))
  have ne (x) : q x ∉ range γ := fun e => (inside x).ne' ((bd _).mpr e)
  have cf := turn_c c cv cq ch ne
  have ends := choose_arc cf (fun x => end_angle c rfl (ne x))
  have choose : ∃ direct : Bool, ∃ a b : I, (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧
      ∃ w : ℝ, Circle.exp w = Circle.exp π ∧
      (∀ x, turn γ (v x) (q x) (a.val * span direct (h x)) < w) ∧
      (∀ x, w < turn γ (v x) (q x) (b.val * span direct (h x))) := by
    have zero (x) : turn γ (v x) (q x) 0 = 0 := by simp [turn,change_const]
    rcases ends with l|r
    · refine ⟨true,0,1,.inl ⟨rfl,rfl⟩,π,rfl,?_,?_⟩
      · intro x; simpa only [show (0:I).val = 0 from rfl,zero_mul,zero] using Real.pi_pos
      intro x; simpa [span] using l x
    refine ⟨false,1,0,.inr ⟨rfl,rfl⟩,-π,?_,?_,?_⟩
    · apply Circle.exp_eq_exp.mpr
      exact ⟨-1,by push_cast; ring⟩
    · intro x
      simp only [show (1:I).val = 1 from rfl,one_mul,span,Bool.false_eq_true,if_false]
      linarith [complement (z := v x) c pos (inside x) (ne x) (h x),r x]
    intro x; simp only [show (0:I).val = 0 from rfl,zero_mul,zero]; exact neg_lt_zero.mpr pi_pos
  obtain ⟨direct,a,b,order,w,ew,lo,hi⟩ := choose
  let F : B × I → ℝ := fun y =>
    turn γ (v y.1) (q y.1) (y.2.val * span direct (h y.1))
  have cs : Continuous fun x => span direct (h x) := by
    cases direct
    · exact ch.sub continuous_const
    exact ch
  have cg : Continuous F :=
    turn_c c (cv.comp continuous_fst) (cq.comp continuous_fst)
      ((continuous_subtype_val.comp continuous_snd).mul (cs.comp continuous_fst))
      (fun p => ne p.1)
  obtain ⟨K,hK,con,roots,proj⟩ := double_projection cg order lo hi
    (fun x => by simp [F,turn,change_const])
  refine ⟨direct,K,hK,con,?_,proj⟩
  rintro ⟨x,t,l⟩ hxt
  obtain ⟨r,s⟩ := roots _ hxt
  have e (u : I) : Circle.exp (F (x,u)) =
      bearing (q x - γ (rot (v x) (u.val * span direct (h x)))) /
        bearing (q x - γ (v x)) := turn_exp c (ne x) _
  refine ⟨hits x,inside x,?_,?_⟩
  · apply beyond (Q := q x) (fun m => ne x ⟨_,m.symm⟩) (fun m => ne x ⟨_,m.symm⟩)
    exact (e t).symm.trans ((congrArg Circle.exp r).trans ew)
  apply beyond (Q := q x) (fun m => ne x ⟨_,m.symm⟩) (fun m => ne x ⟨_,m.symm⟩)
  have es : Circle.exp (F (x,l) - F (x,1)) = Circle.exp (-w) := congrArg Circle.exp s
  rw [Circle.exp_sub,e,e,show (1:I).val = 1 from rfl,one_mul,span_end,
    div_div_div_cancel_right,Circle.exp_neg,ew] at es
  rw [es, ← Circle.exp_neg]
  apply Circle.exp_eq_exp.mpr
  exact ⟨-1,by push_cast; ring⟩

/-- The nonliftability input is the consequence needed from Hugelmeyer's
odd wrapping lemma. A connected choice of triangles and returns is output. -/
theorem side_sweep (c : Continuous γ) (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (h : B → ℝ) (ch : Continuous h)
    (nz : ∀ t z, residual ρ (γ z) (γ (rot z (h t))) ≠ 0)
    (a : B) (wrap : RelativePhase.Essential ∅ (test γ ρ (h a))) :
    ∃ direct : Bool, ∃ K : Set ((B × Circle) × I × I), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, Returns γ ρ direct (h p.1.1) p.1.2 p.2) ∧
      ∀ t : B, ∃ z s, ((t,z),s) ∈ K := by
  let H : B × Circle → Circle := fun p => test γ ρ (h p.1) p.2
  have cu : Continuous (fun p : B × Circle => γ p.2) := c.comp continuous_snd
  have cv := c.comp (rot_c (continuous_snd (X := B) (Y := Circle)) (ch.comp continuous_fst))
  have base := (continuous_const (y := Complex.I)).mul (cv.sub cu)
  have chH : Continuous H := by
    refine continuous_bearing (f := fun p : B × Circle => residual ρ (γ p.2) (γ (rot p.2 (h p.1)))) ?_ (fun p => nz p.1 p.2)
    exact (Complex.continuous_ofReal.comp (cr.comp (cu.add base))).add
      ((Complex.continuous_ofReal.comp (cr.comp (cv.add base))).mul continuous_const)
  obtain ⟨S,cs,con,level,proj⟩ :=
    RelativePhase.spanning_level (a := a) isClosed_empty chH wrap
      (fun _ e => e.elim) axis axis_ne
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp con
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  have marks (x : S) := read_axis (nz x.val.1 x.val.2) (level _ x.property)
  obtain ⟨direct,L,cl,cn,r,onto⟩ := mark_family c pos bd
    (continuous_snd.comp (continuous_subtype_val (p := fun x => x ∈ S)))
    (ch.comp (continuous_fst.comp continuous_subtype_val))
    (fun x => (bd _).mp (marks x).1) (fun x => (marks x).2)
  let g : S × I × I → (B × Circle) × I × I := fun p => (p.1.val,p.2)
  have cg : Continuous g :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨direct,g '' L,cl.image cg,cn.image _ cg.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact r p hp
  intro t
  obtain ⟨z,hz⟩ := proj t
  obtain ⟨s,hs⟩ := onto ⟨(t,z),hz⟩
  exact ⟨z,s,_,hs,rfl⟩

theorem rot_ne (z : Circle) {h : ℝ} (m : h ∈ Ioo (0:ℝ) 1) : rot z h ≠ z := by
  intro e
  obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp (mul_eq_left.mp e)
  have f : h = (k:ℝ) := mul_left_cancel₀ two_pi_pos.ne' (hk.trans (mul_comm _ _))
  rw [f] at m
  have h0 : 0 < k := by exact_mod_cast m.1
  have h1 : k < 1 := by exact_mod_cast m.2
  omega

theorem square_of_zero (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    {U V : ℂ} (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : V ≠ U)
    (e : residual ρ U V = 0) : Exchange.HasCenteredSquare (range γ) := by
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  simp [residual] at re im
  apply Exchange.square_of_centered_diagonals hu hv ((bd _).mp im) ((bd _).mp re)
  · exact sub_ne_zero.mpr (SidePasting.F_ne ne.symm (F := fourth U V) rfl).1
  · unfold third fourth
    linear_combination -(V-U) * Complex.I_mul_I
  unfold third fourth
  ring

theorem strict_gain {h : ℝ} {t : I × I} {dir : Bool}
    (inj : Function.Injective γ) (m : h ∈ Ioo (0:ℝ) 1) (hr : Returns γ ρ dir h z t) :
    √2 * ‖γ (rot z h) - γ z‖ < ‖γ (rot z (t.1.val * span dir h)) - γ z‖ := by
  obtain ⟨_,_,⟨q,hq,hw⟩,_⟩ := hr
  have ne : γ (rot z h) ≠ γ z := inj.ne (rot_ne z m)
  have diag : fourth (γ z) (γ (rot z h)) - γ z =
      Encounter.P * (γ (rot z h) - γ z) := by unfold fourth Encounter.P; ring
  rw [hw,add_sub_cancel_left,diag,norm_mul,norm_mul,Encounter.P_norm,
    Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ q)]
  exact lt_mul_of_one_lt_left (mul_pos (by positivity)
    (norm_pos_iff.mpr (sub_ne_zero.mpr ne))) hq

def HasReturn (γ : Circle → ℂ) (ρ : ℂ → ℝ) (dir : Bool) (h : ℝ) :=
  ∃ z t, Returns γ ρ dir h z t

/-- One orientation works for all gaps. If both directions fail, possibly
at entirely different gaps, a single compact band detects the conflict. -/
theorem every_gap (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) :
    ∃ dir : Bool, ∀ h ∈ Ioo (0:ℝ) 1, HasReturn γ ρ dir h := by
  by_contra! bad
  obtain ⟨x,hx,bx⟩ := bad true
  obtain ⟨y,hy,by'⟩ := bad false
  let l := min x (min y (1/2))
  let r := max x (max y (1/2))
  have lr : l ≤ r := (min_le_left _ _).trans (le_max_left _ _)
  haveI : ConnectedSpace (Icc l r) := isConnected_iff_connectedSpace.mp (isConnected_Icc lr)
  have m : Icc l r ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo
    (lt_min hx.1 (lt_min hy.1 (by norm_num))) (max_lt hx.2 (max_lt hy.2 (by norm_num)))
  have nz (t : Icc l r) (w : Circle) :
      residual ρ (γ w) (γ (rot w t.val)) ≠ 0 := fun e =>
    miss (square_of_zero bd (mem_range_self _) (mem_range_self _)
      (inj.ne (rot_ne w (m t.property))) e)
  let a : Icc l r := ⟨1/2, (min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨dir,K,_,_,hits,onto⟩ := side_sweep c cr pos bd Subtype.val
    continuous_subtype_val nz a wrap
  have found (t : Icc l r) : HasReturn γ ρ dir t.val := by
    obtain ⟨w,u,hw⟩ := onto t
    exact ⟨w,u,hits _ hw⟩
  cases dir
  · exact by' (found ⟨y, (min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩)
  exact bx (found ⟨x,min_le_left _ _,le_max_left _ _⟩)

/-- For a gap g measured in the indicated direction, no point of any
such arc is farther from its start than sqrt(2) times its endpoint distance. -/
def Controlled (γ : Circle → ℂ) (g : ℝ) : Prop :=
  ∀ z : Circle, ∀ t : I,
    ‖γ (rot z (t.val*g)) - γ z‖ ≤ √2 * ‖γ (rot z g) - γ z‖

/-- A square from two single-gap tests. The last implication is the
external winding input, stated explicitly, only at gap one half. -/
theorem square_of_two_gaps (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (f : Controlled γ a) (g : Controlled γ (-b)) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨dir,h⟩ := every_gap c inj cr pos bd miss (wrap miss)
  cases dir
  · have hm : 1-b ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hb.2],by linarith [hb.1]⟩
    obtain ⟨z,t,m⟩ := h (1-b) hm
    have lt := strict_gain inj hm m
    have eq : rot z (1-b) = rot z (-b) := by
      rw [sub_eq_add_neg,rot_add]
      simp [rot,Circle.exp_two_pi]
    rw [eq, show span false (1-b) = -b by simp [span]] at lt
    exact (not_le_of_gt lt) (g z t.1)
  obtain ⟨z,t,m⟩ := h a ha
  exact (not_le_of_gt (strict_gain inj ha m)) (f z t.1)

/-- A geometric test using only the boundary. There is no inside predicate,
angle lift, or winding number in this condition. The gap is signed. -/
def Pattern (γ : Circle → ℂ) (g : ℝ) : Prop :=
  ∃ (z : Circle) (t l : I) (q p : ℝ), 1 < q ∧ 1 < p ∧
    let U := γ z
    let V := γ (rot z g)
    third U V ∈ range γ ∧
    γ (rot z (t.val*g)) = U + (q:ℂ)*(fourth U V - U) ∧
    γ (rot z (l.val*g)) = V + (p:ℂ)*(fourth U V - V)

theorem pattern_of_return {dir : Bool} {h : ℝ}
    (r : HasReturn γ ρ dir h) : Pattern γ (span dir h) := by
  obtain ⟨z,t,hy,_,⟨q,hq,hw⟩,⟨p,hp,hl⟩⟩ := r
  refine ⟨z,t.1,t.2,q,p,hq,hp,?_⟩
  dsimp only
  rw [span_end]
  exact ⟨hy,hw,hl⟩

/-- The orientation may be chosen once for every positive gap size.
The value false reverses traversal, keeping the same geometric quarter turn. -/
theorem patterns_all_sizes (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) :
    (∀ a ∈ Ioo (0:ℝ) 1, Pattern γ a) ∨ (∀ b ∈ Ioo (0:ℝ) 1, Pattern γ (-b)) := by
  obtain ⟨dir,r⟩ := every_gap c inj cr pos bd miss wrap
  cases dir
  · right
    intro b hb
    have hm : 1-b ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hb.2],by linarith [hb.1]⟩
    have p := pattern_of_return (r (1-b) hm)
    rwa [show span false (1-b) = -b by simp [span]] at p
  left
  intro a ha
  have p := pattern_of_return (r a ha)
  rwa [show span true a = a from rfl] at p

theorem square_of_blocked_arcs (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (f : ¬ Pattern γ a) (g : ¬ Pattern γ (-b)) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  rcases patterns_all_sizes c inj cr pos bd miss (wrap miss) with h|h
  · exact f (h a ha)
  exact g (h b hb)

end SquarePeg.ArcReturn
