import SquarePeg.ArcBalance

/-! # Comparing original parallelograms through a scalar constraint

For a phase without a real argument, two points of the same height
can realize any continuously requested relative angle. Apply this
to the signed error on a protected family of parallelograms.
-/

noncomputable section
namespace SquarePeg.ChordSplit
open Set Real RelativePhase AlignedIncidence InvariantFour Exchange ContactTurn ArcBalance
open scoped unitInterval ComplexConjugate

variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem dominant {f g : X → ℂ} (cf : Continuous f) (cg : Continuous g)
    (nf : ∀ x, f x ≠ 0) (ns : ∀ x, f x + g x ≠ 0) (bound : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    Essential (∅ : Set X) (fun x => bearing (f x)) ↔
    Essential (∅ : Set X) (fun x => bearing (f x + g x)) := by
  let H := fun p : I × X => f p.2 + ((p.1:ℝ):ℂ)*g p.2
  have ch : Continuous H := by unfold H; fun_prop
  have nz : ∀ p, H p ≠ 0 := by
    rintro ⟨t,x⟩ e
    change f x + ((t:ℝ):ℂ)*g x = 0 at e
    rcases t.property.2.eq_or_lt with ht|ht
    · rw [ht,Complex.ofReal_one,one_mul] at e
      exact ns x e
    have eq := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1] at eq
    exact (lt_irrefl ‖f x‖) (calc
      ‖f x‖ = (t:ℝ) * ‖g x‖ := eq
      _ ≤ (t:ℝ) * ‖f x‖ := mul_le_mul_of_nonneg_left (bound x) t.property.1
      _ < ‖f x‖ := mul_lt_of_lt_one_left (norm_pos_iff.mpr (nf x)) ht)
  have c := continuous_bearing ch nz
  have e₀ (x : X) : bearing (H (0,x)) = bearing (f x) := by simp [H]
  have e₁ (x : X) : bearing (H (1,x)) = bearing (f x + g x) := by simp [H]
  exact ⟨fun h => essential_homotopy h _ c 0 1 e₀ e₁ (fun _ _ h => h.elim),
    fun h => essential_homotopy h _ c 1 0 e₁ e₀ (fun _ _ h => h.elim)⟩

theorem scaled (h : ℝ) (f : Circle) :
    ‖((Real.exp h):ℂ) * (f:ℂ)‖ = Real.exp h ∧
    bearing (((Real.exp h):ℂ) * (f:ℂ)) = f := by
  have e : ‖((Real.exp h):ℂ) * (f:ℂ)‖ = Real.exp h := by
    rw [norm_mul, Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  refine ⟨e,Circle.ext ?_⟩
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos h).ne')
  have eq (z : ℂ) : (‖z‖:ℂ) * (bearing z:ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
  have r := eq (((Real.exp h):ℂ) * (f:ℂ))
  rwa [e] at r

/-- The angle can be chosen as a continuous function of both points. -/
theorem equal_height [ConnectedSpace X] {F : X → Circle}
    (cf : Continuous F) (ess : Essential ∅ F) {h : X → ℝ} (ch : Continuous h)
    {θ : X × X → ℝ} (ct : Continuous θ) :
    ∃ x y, h x = h y ∧ F x = Circle.exp (θ (x,y)) * F y := by
  let A (x : X) := ((Real.exp (h x)):ℂ) * (F x:ℂ)
  let W (p : X × X) := Circle.exp (θ p) * F p.2
  let B (p : X × X) := ((Real.exp (h p.2)):ℂ) * (W p:ℂ)
  have ca : Continuous A := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ch)).mul
    (continuous_subtype_val.comp cf)
  have cw : Continuous W := (Circle.exp.continuous.comp ct).mul (cf.comp continuous_snd)
  have cb : Continuous B := (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (ch.comp continuous_snd))).mul (continuous_subtype_val.comp cw)
  have na (x : X) : ‖A x‖ = Real.exp (h x) := (scaled _ _).1
  have nb (p : X × X) : ‖B p‖ = Real.exp (h p.2) := (scaled _ _).1
  have ba (x : X) : bearing (A x) = F x := (scaled _ _).2
  have bb (p : X × X) : bearing (B p) = W p := (scaled _ _).2
  let H := fun p : X × X => A p.1 - B p
  have cH : Continuous H := (ca.comp continuous_fst).sub cb
  by_cases hit : ∃ p, H p = 0
  · obtain ⟨⟨x,y⟩,e⟩ := hit
    have eq : A x = B (x,y) := sub_eq_zero.mp e
    have k := congrArg norm eq
    rw [na,nb] at k
    exact ⟨x,y,Real.exp_injective k,by rw [← ba x,eq,bb]⟩
  push_neg at hit
  obtain ⟨l,_,low⟩ := isCompact_univ.exists_isMinOn univ_nonempty ch.continuousOn
  obtain ⟨u,_,high⟩ := isCompact_univ.exists_isMaxOn univ_nonempty ch.continuousOn
  have ea : Essential (∅ : Set X) (fun x => bearing (A x)) := by simpa only [ba] using ess
  have el : Essential (∅ : Set X) (fun x => bearing (H (x,l))) := by
    have c := (cb.comp (continuous_id.prodMk (continuous_const (y := l)))).neg
    exact (dominant ca c (fun x => norm_pos_iff.mp ((na x).symm ▸ Real.exp_pos (h x)))
      (fun x => hit (x,l)) (fun x => by
        change ‖-B (x,l)‖ ≤ ‖A x‖
        rw [norm_neg,nb,na]
        exact Real.exp_le_exp.mpr (low (mem_univ x)))).mp ea
  have eu : Essential (∅ : Set X) (fun x => bearing (H (x,u))) :=
    essential_homotopy el (fun p : X × X => bearing (H p.swap))
      ((continuous_bearing cH hit).comp continuous_swap) l u
      (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h.elim)
  have c := (cb.comp (continuous_id.prodMk (continuous_const (y := u)))).neg
  have eu' : Essential (∅ : Set X) (fun x => bearing (-B (x,u) + A x)) := by
    simpa only [H, sub_eq_neg_add] using eu
  have e : Essential (∅ : Set X) (fun x => bearing (-B (x,u))) := by
    refine (dominant c ca ?_ ?_ ?_).mpr eu'
    · intro x
      change -B (x,u) ≠ 0
      apply norm_pos_iff.mp
      rw [norm_neg,nb]
      exact Real.exp_pos _
    · intro x
      change -B (x,u) + A x ≠ 0
      rw [← sub_eq_neg_add]
      exact hit (x,u)
    · intro x
      change ‖A x‖ ≤ ‖-B (x,u)‖
      rw [norm_neg,nb,na]
      exact Real.exp_le_exp.mpr (high (mem_univ x))
  exfalso
  apply e
  refine ⟨fun x => π + θ (x,u) + Complex.arg (F u:ℂ),
    (continuous_const.add (ct.comp (continuous_id.prodMk continuous_const))).add continuous_const,
    ?_,fun _ hx => hx.elim⟩
  intro x
  rw [Circle.exp_add,Circle.exp_add,Circle.exp_arg,mul_assoc,← show W (x,u) =
    Circle.exp (θ (x,u)) * F u from rfl]
  have neg : -B (x,u) = ((Real.exp (h u)):ℂ) * ((Circle.exp π * W (x,u) : Circle):ℂ) := by
    simp [B,Circle.coe_exp,Complex.exp_pi_mul_I]
  change Circle.exp π * W (x,u) = bearing (-B (x,u))
  rw [neg,(scaled _ _).2]


/-- A whole connected set of pairs at equal height still carries the
obstruction. In particular, the two points can have opposite phases. -/
theorem relative_pairs [ConnectedSpace X] {F : X → Circle}
    (cf : Continuous F) (ess : Essential ∅ F) {h : X → ℝ} (ch : Continuous h) :
    ∃ K : Set (X × X), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, h p.1 = h p.2) ∧
      Essential (∅ : Set K) (fun p => F p.val.1 / F p.val.2) := by
  let Z := {p : X × X | h p.1 = h p.2}
  have cz : IsClosed Z := isClosed_eq (ch.comp continuous_fst) (ch.comp continuous_snd)
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp cz.isCompact
  let G : X × X → Circle := fun p => F p.1 / F p.2
  have cg : Continuous G := (cf.comp continuous_fst).div' (cf.comp continuous_snd)
  have ne : Essential (∅ : Set Z) (fun p => G p.val) := by
    rintro ⟨g,cg',he,_⟩
    obtain ⟨u,hu⟩ := ContinuousMap.exists_restrict_eq cz (⟨g,cg'⟩ : ContinuousMap Z ℝ)
    obtain ⟨x,y,eq,e⟩ := equal_height cf ess ch
      (θ := fun p => u p + π) (u.continuous.add continuous_const)
    let p : Z := ⟨(x,y),eq⟩
    have ee : Circle.exp (u (x,y)) = F x / F y :=
      (congrArg Circle.exp (show u (x,y) = g p from DFunLike.congr_fun hu p)).trans (he p)
    rw [Circle.exp_add,ee,mul_right_comm,div_mul_cancel] at e
    have bad : (1 : Circle) = Circle.exp π := mul_left_cancel (by simpa using e :
      F x * 1 = F x * Circle.exp π)
    have b := congrArg (fun z : Circle => (z:ℂ)) bad
    norm_num [Circle.coe_exp,Complex.exp_pi_mul_I] at b
  obtain ⟨x,hx⟩ := essential_component ne (cg.comp continuous_subtype_val)
  let A := connectedComponent x
  letI : CompactSpace ↥A := isCompact_iff_compactSpace.mp
    (isClosed_connectedComponent (x := x)).isCompact
  letI : ConnectedSpace ↥A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let m : ↥A → X × X := fun y => y.val.val
  have cm : Continuous m := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨range m,isCompact_range cm,isConnected_range cm,?_,essential_image hx m cm G
    (fun _ => rfl)⟩
  rintro _ ⟨y,rfl⟩
  exact y.val.property

variable {G : Set ℂ} {S : Set Four} {r d : ℝ}

def phase (a : ℂ) (b : Four) := bearing (miss a b)

theorem continuous_phase {a : ℂ} (ne : ∀ b ∈ S, miss a b ≠ 0) :
    Continuous (fun x : S => phase a x.val) := by
  apply continuous_bearing _ (fun x => ne _ x.property)
  unfold miss left q
  apply Continuous.mul (by fun_prop)
  exact Complex.continuous_conj.comp (by fun_prop)

def Pairs (S : Set Four) (a : ℂ) (h : S → ℝ) (K : Set (S × S)) : Prop :=
  IsCompact K ∧ IsConnected K ∧ (∀ p ∈ K, h p.1 = h p.2) ∧
    Essential (∅ : Set K) (fun p => phase a p.val.1.val / phase a p.val.2.val)

theorem square_or_pairs {Γ : Circle → ℂ} (hc : Continuous Γ)
    (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∃ S a, Turns (range Γ) r d S ∧ Short S ∧ Quarter a ∧ (∀ b ∈ S, miss a b ≠ 0) ∧
      ∀ h : S → ℝ, Continuous h → ∃ K, Pairs S a h K := by
  by_cases hn : HasCenteredSquare (range Γ)
  · exact Or.inl hn
  obtain ⟨δ,hd,h⟩ := (square_or_short_turns hc hi).resolve_left hn
  refine Or.inr ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨d,hp,S,hs,short⟩ := h r hr
  obtain ⟨a,ha,n,e⟩ := direction hn hs hr.1
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hs.1
  letI : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp hs.2.1
  exact ⟨d,hp,S,a,hs,short,ha,n,fun _ ch => relative_pairs (continuous_phase n) e ch⟩


/-- A prescribed relative phase is attained on the equal-height set,
including the phase that cancels a positive weighted sum. -/
theorem opposite {a : ℂ} {h : S → ℝ} {K : Set (S × S)}
    (n : ∀ b ∈ S, miss a b ≠ 0) (pairs : Pairs S a h K) :
    ∃ x y : S, (x,y) ∈ K ∧ x ≠ y ∧ h x = h y ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
        (s:ℂ) * miss a x.val + (t:ℂ) * miss a y.val = 0 := by
  obtain ⟨_,_,eq,ess⟩ := pairs
  have c := continuous_phase n
  have neg : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  have nz : Circle.exp π ≠ 1 := by
    intro e
    rw [e,Circle.coe_one] at neg
    norm_num at neg
  obtain ⟨⟨⟨x,y⟩,hp⟩,e⟩ := hit ess
    (((c.comp continuous_fst).div' (c.comp continuous_snd)).comp continuous_subtype_val)
    (fun _ h => h.elim) _ nz
  change phase a x.val / phase a y.val = Circle.exp π at e
  have xy : x ≠ y := by
    intro he
    rw [he,div_self'] at e
    exact nz e.symm
  have ee := congrArg (fun z : Circle => (z:ℂ)) (div_eq_iff_eq_mul.mp e)
  change (phase a x.val : ℂ) = ((Circle.exp π * phase a y.val : Circle) : ℂ) at ee
  rw [Circle.coe_mul,neg,neg_one_mul] at ee
  have rad (b : Four) : (‖miss a b‖:ℂ) * (phase a b:ℂ) = miss a b :=
    Complex.norm_mul_exp_arg_mul_I _
  refine ⟨x,y,hp,xy,eq _ hp,‖miss a y.val‖,‖miss a x.val‖,norm_pos_iff.mpr (n _ y.property),
    norm_pos_iff.mpr (n _ x.property),?_⟩
  have ex := rad x.val
  rw [ee] at ex
  linear_combination -(‖miss a y.val‖:ℂ) * ex - (‖miss a x.val‖:ℂ) * rad y.val

theorem exact_average {a : ℂ} {x y : Four} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (he : q x = q y) (nq : q x ≠ 0)
    (e : (s:ℂ) * miss a x + (t:ℂ) * miss a y = 0) :
    ∃ u ∈ Ioo (0:ℝ) 1,
      (u:ℂ) * left x + (1-(u:ℂ)) * left y = a * q x := by
  have st : 0 < s+t := add_pos hs ht
  refine ⟨s/(s+t),⟨div_pos hs st,(div_lt_one st).mpr (by linarith)⟩,?_⟩
  have m : (s:ℂ)*(left x-a*q x) + (t:ℂ)*(left y-a*q x) = 0 := by
    unfold miss at e
    rw [← he] at e
    apply mul_right_cancel₀ (show conj (q x) ≠ 0 by simpa using nq)
    linear_combination e
  have st' : (s:ℂ)+t ≠ 0 := by exact_mod_cast st.ne'
  rw [Complex.ofReal_div,Complex.ofReal_add]
  field_simp
  linear_combination m

/-- If the chord direction has a real argument, the two placements
have exactly the same vector, including its physical length. -/
theorem same_vector {a : ℂ} {h : S → ℝ} {K : Set (S × S)}
    (hr : 0 < r) (hs : Turns G r d S) (n : ∀ b ∈ S, miss a b ≠ 0)
    (pairs : Pairs S a h K) (lift : ∀ x : S, Circle.exp (h x) = bearing (q x.val)) :
    ∃ x y : S, (x,y) ∈ K ∧ x ≠ y ∧ q x.val = q y.val ∧
      ∃ u ∈ Ioo (0:ℝ) 1, (u:ℂ) * left x.val + (1-(u:ℂ)) * left y.val = a * q x.val := by
  obtain ⟨x,y,hp,xy,e,s,t,ps,pt,zero⟩ := opposite n pairs
  have side (b : S) : ‖q b.val‖ = r := (hs.2.2.2.1 b.val b.property).2.2
  have rep (b : S) : (r:ℂ) * (Circle.exp (h b):ℂ) = q b.val := by
    rw [lift,← side b]
    exact Complex.norm_mul_exp_arg_mul_I _
  have eq : q x.val = q y.val := by rw [← rep x,e,rep]
  exact ⟨x,y,hp,xy,eq,exact_average ps pt eq
    (norm_pos_iff.mp (by rwa [side])) zero⟩


/-- At fixed vector a forward start cannot equal a reverse start.
The strict bounds come from the positive complementary gap. -/
theorem short_splice (hs : Turns G r d S) (small : Short S)
    {x y : Four} (hx : x ∈ S) (hy : y ∈ S) (eq : q x = q y) :
    Genuine G (x.1,y.2) := by
  have gx := (hs.2.2.2.1 x hx).1
  have gy := (hs.2.2.2.1 y hy).1
  have m : y.2.2 + x.1.2 = y.2.1 + x.1.1 := by
    unfold q at eq
    linear_combination eq + gy.2.2.2.2.1
  have n : x.1.1 ≠ y.2.2 := by
    intro e
    have e' : x.1.2 = y.2.1 := by linear_combination m + e
    obtain ⟨g,D,mem⟩ := small
    obtain ⟨u,hu,lu,ru⟩ := mem x hx
    obtain ⟨v,hv,lv,rv⟩ := mem y hy
    obtain ⟨a,b,c,d,ab,bc,cd,da,ex,gu⟩ := GapSlice.coordinates D hu ru
    obtain ⟨j,k,l,t,jk,kl,lt,tj,ey,gv⟩ := GapSlice.coordinates D hv rv
    rw [ex,ey] at e e'
    change g a = g t at e
    change g b = g l at e'
    have f := D.gap_eq ab (by linarith)
    rw [e,e'] at f
    linarith [D.gap_eq lt (by linarith)]
  refine ⟨gx.1,gx.2.1,gy.2.2.1,gy.2.2.2.1,m,n,?_⟩
  intro e
  exact n (by linear_combination e - m)

theorem split_ratio {K : Type*} [TopologicalSpace K] {A B C : K → Circle}
    (ess : Essential ∅ (fun p => A p / C p)) :
    Essential ∅ (fun p => A p / B p) ∨ Essential ∅ (fun p => B p / C p) := by
  by_contra bad
  simp only [not_or,Essential,not_not] at bad
  obtain ⟨⟨f,cf,ef,_⟩,⟨g,cg,eg,_⟩⟩ := bad
  refine ess ⟨fun p => f p + g p,cf.add cg,?_,fun _ h => h.elim⟩
  intro p
  rw [Circle.exp_add,ef,eg]
  simp

def Bracket (G : Set ℂ) (S : Set Four) (a : ℂ) : Prop :=
  ∃ x ∈ S, ∃ y : Four, Genuine G y ∧ (x.1 = y.1 ∨ x.2 = y.2) ∧
    q x = q y ∧ left x ≠ left y ∧ ∃ u ∈ Ioo (0:ℝ) 1,
      (u:ℂ) * left x + (1-(u:ℂ)) * left y = a * q x

theorem ratio_bracket {K : Type*} [TopologicalSpace K] {a : ℂ}
    {f g : K → Four} (cf : Continuous f) (cg : Continuous g)
    (nf : ∀ p, miss a (f p) ≠ 0) (ng : ∀ p, miss a (g p) ≠ 0)
    (ess : Essential ∅ (fun p => phase a (f p) / phase a (g p)))
    (mem : ∀ p, f p ∈ S) (gen : ∀ p, Genuine G (g p))
    (same : ∀ p, (f p).1 = (g p).1 ∨ (f p).2 = (g p).2)
    (eq : ∀ p, q (f p) = q (g p)) : Bracket G S a := by
  have cm : Continuous (miss a) := by
    unfold miss left q
    apply Continuous.mul (by fun_prop)
    exact Complex.continuous_conj.comp (by fun_prop)
  have c := (continuous_bearing (cm.comp cf) nf).div' (continuous_bearing (cm.comp cg) ng)
  have neg : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  have nz : Circle.exp π ≠ 1 := by
    intro e
    rw [e,Circle.coe_one] at neg
    norm_num at neg
  obtain ⟨p,e⟩ := hit ess c (fun _ h => h.elim) _ nz
  change phase a (f p) / phase a (g p) = Circle.exp π at e
  have ne : left (f p) ≠ left (g p) := by
    intro h
    unfold phase miss at e
    rw [eq p,h,div_self'] at e
    exact nz e.symm
  have nq : q (f p) ≠ 0 := by
    intro z
    exact nf p (by simp [miss,z])
  have ee := congrArg (fun z : Circle => (z:ℂ)) (div_eq_iff_eq_mul.mp e)
  change (phase a (f p) : ℂ) = ((Circle.exp π * phase a (g p) : Circle) : ℂ) at ee
  rw [Circle.coe_mul,neg,neg_one_mul] at ee
  have rad (b : Four) : (‖miss a b‖:ℂ) * (phase a b:ℂ) = miss a b :=
    Complex.norm_mul_exp_arg_mul_I _
  refine ⟨f p,mem p,g p,gen p,same p,eq p,ne,
    exact_average (norm_pos_iff.mpr (ng p)) (norm_pos_iff.mpr (nf p)) (eq p) nq ?_⟩
  have ex := rad (f p)
  rw [ee] at ex
  linear_combination -(‖miss a (g p)‖:ℂ) * ex - (‖miss a (f p)‖:ℂ) * rad (g p)


theorem shared_base {a : ℂ} (hn : ¬ HasCenteredSquare G) (hr : 0 < r)
    (hs : Turns G r d S) (small : Short S) (ha : Quarter a)
    (ne : ∀ b ∈ S, miss a b ≠ 0) {h : S → ℝ} {K : Set (S × S)}
    (pairs : Pairs S a h K) (lift : ∀ x : S, Circle.exp (h x) = bearing (q x.val)) :
    Bracket G S a := by
  let f : K → Four := fun p => p.val.1.val
  let g : K → Four := fun p => p.val.2.val
  let b : K → Four := fun p => ((f p).1,(g p).2)
  have cf : Continuous f := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have cg : Continuous g := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have cb : Continuous b := cf.fst.prodMk cg.snd
  have side (x : S) : ‖q x.val‖ = r := (hs.2.2.2.1 x.val x.property).2.2
  have rep (x : S) : (r:ℂ) * (Circle.exp (h x):ℂ) = q x.val := by
    rw [lift,← side x]
    exact Complex.norm_mul_exp_arg_mul_I _
  have eq (p : K) : q (f p) = q (g p) := by
    unfold f g
    rw [← rep p.val.1,pairs.2.2.1 _ p.property,rep]
  have gen (p : K) : Genuine G (b p) :=
    short_splice hs small p.val.1.property p.val.2.property (eq p)
  have nb (p : K) : miss a (b p) ≠ 0 := by
    have nz : ‖q (b p)‖ ≠ 0 := (side p.val.1).symm ▸ hr.ne'
    have hm := mul_ne_zero (err_ne hn (gen p)) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr nz))
    rw [factor (gen p)] at hm
    intro e
    rcases ha with rfl|rfl <;> simp [e] at hm
  rcases split_ratio (A := fun p => phase a (f p)) (B := fun p => phase a (b p))
    (C := fun p => phase a (g p)) pairs.2.2.2 with first|second
  · exact ratio_bracket cf cb (fun p => ne _ p.val.1.property) nb first
      (fun p => p.val.1.property) gen (fun _ => Or.inl rfl) (fun _ => rfl)
  have inv : Essential ∅ (fun p => phase a (g p) / phase a (b p)) := by
    rintro ⟨v,cv,ev,_⟩
    refine second ⟨fun p => -v p,cv.neg,?_,fun _ h => h.elim⟩
    intro p
    rw [Circle.exp_neg,ev,inv_div]
  exact ratio_bracket cg cb (fun p => ne _ p.val.2.property) nb inv
    (fun p => p.val.2.property) gen (fun _ => Or.inr rfl) (fun p => (eq p).symm)

theorem square_or_bracket {Γ : Circle → ℂ} (hc : Continuous Γ)
    (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∃ S a, Turns (range Γ) r d S ∧ Short S ∧ Quarter a ∧
      (Bracket (range Γ) S a ∨ Essential (∅ : Set S) (fun x => bearing (q x.val))) := by
  by_cases hn : HasCenteredSquare (range Γ)
  · exact Or.inl hn
  obtain ⟨δ,hd,h⟩ := (square_or_pairs hc hi).resolve_left hn
  refine Or.inr ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨d,hp,S,a,hs,short,ha,n,go⟩ := h r hr
  refine ⟨d,hp,S,a,hs,short,ha,or_iff_not_imp_right.mpr ?_⟩
  unfold Essential
  intro h'
  obtain ⟨f,cf,ef,_⟩ := not_not.mp h'
  obtain ⟨K,hK⟩ := go f cf
  exact shared_base hn hr.1 hs short ha n hK ef


open BalancedContinuum

/-- At an intersection of the diagonal lines, the two components
are exactly their signed displacements from bisection. -/
def projection (v w : ℂ) : ℝ := v.re*w.re + v.im*w.im

def oppositeEdge (b : Four) := b.2.1 - b.2.2

theorem difference (b : Four) :
    q b + oppositeEdge b = firstDiag b - secondDiag b ∧
    defect b = q b - oppositeEdge b := by
  unfold q oppositeEdge firstDiag secondDiag defect
  constructor <;> ring

theorem component_formula {b : Four} {j k : ℝ}
    (h : defect b = ((j:ℂ)+(k:ℂ)*Complex.I) * (q b + oppositeEdge b))
    (e : secondDiag b = Complex.I * firstDiag b ∨
         secondDiag b = -(Complex.I * firstDiag b)) :
    (projection (defect b) (firstDiag b) = (j+k)*‖firstDiag b‖^2 ∧
     projection (defect b) (secondDiag b) = (k-j)*‖firstDiag b‖^2) ∨
    (projection (defect b) (firstDiag b) = (j-k)*‖firstDiag b‖^2 ∧
     projection (defect b) (secondDiag b) = -(j+k)*‖firstDiag b‖^2) := by
  rw [(difference b).1] at h
  rcases e with e|e
  · left
    rw [h,e]
    constructor <;> simp [projection,Complex.sq_norm,Complex.normSq_apply] <;> ring
  · right
    rw [h,e]
    constructor <;> simp [projection,Complex.sq_norm,Complex.normSq_apply] <;> ring

theorem one_bisection {b : Four} {s : ℝ}
    (h : defect b = (s:ℂ)*(1+Complex.I) * (q b + oppositeEdge b))
    (e : secondDiag b = Complex.I * firstDiag b ∨
         secondDiag b = -(Complex.I * firstDiag b)) :
    (defect b = (2:ℂ)*s * firstDiag b ∧ projection (defect b) (secondDiag b) = 0) ∨
    (defect b = -(2:ℂ)*s * secondDiag b ∧ projection (defect b) (firstDiag b) = 0) := by
  rw [(difference b).1] at h
  rcases e with e|e
  · left
    rw [h,e]
    constructor
    · linear_combination -(s:ℂ) * firstDiag b * Complex.I_sq
    simp [projection]
    ring
  · right
    rw [h,e]
    constructor
    · linear_combination (s:ℂ) * firstDiag b * Complex.I_sq
    simp [projection]
    ring

/-- If both projected midpoint errors vanish, there is no residual
ambiguity about the common midpoint. -/
theorem both_bisections {b : Four}
    (m : b.1.1 ∈ G ∧ b.1.2 ∈ G ∧ b.2.1 ∈ G ∧ b.2.2 ∈ G)
    (n : firstDiag b ≠ 0)
    (e : secondDiag b = Complex.I * firstDiag b ∨
         secondDiag b = -(Complex.I * firstDiag b))
    (p : projection (defect b) (firstDiag b) = 0)
    (r : projection (defect b) (secondDiag b) = 0) :
    HasCenteredSquare G := by
  have d : projection (defect b) (Complex.I * firstDiag b) = 0 := by
    rcases e with u|u
    · rwa [← u]
    rw [u] at r
    simp only [projection,Complex.neg_re,Complex.neg_im] at r
    unfold projection
    linarith
  have sq : ‖defect b‖^2 * ‖firstDiag b‖^2 = 0 := by
    have id (v w : ℂ) : ‖v‖^2 * ‖w‖^2 =
        (projection v w)^2 + (projection v (Complex.I*w))^2 := by
      simp [projection,Complex.sq_norm,Complex.normSq_apply]
      ring
    rw [id,p,d]
    ring
  have z := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp sq).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr n))))
  have mid : b.2.2 + b.1.2 = b.2.1 + b.1.1 := by
    unfold defect at z
    linear_combination z
  obtain ⟨y,y',w,x⟩ := m
  rcases e with u|u
  · exact square_of_centered_diagonals y y' w x n u mid
  have rev : b.1.2 - b.2.2 = Complex.I * firstDiag b := by
    unfold secondDiag at u
    linear_combination -u
  exact square_of_centered_diagonals y x w y' n rev ((add_comm _ _).trans mid)

end SquarePeg.ChordSplit
end
