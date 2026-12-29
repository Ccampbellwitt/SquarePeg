import SquarePeg.ContactTurn
import SquarePeg.OrderedDeformation

/-! # Simultaneous tests on two opposite arcs at fixed side length

A winding family remains the starting face. The two additional contacts
move on disjoint arcs. Midpoint matching is required on the initial face
only. An exact diagonal match inside the deformation need not be a square.
-/

noncomputable section
namespace SquarePeg.ArcBalance
open Set Real ChartBundle InvariantFour BalancedContinuum Exchange
  TurnLabels RelativePhase AlignedIncidence ContactTurn
open scoped unitInterval

variable {γ : ℝ → ℂ} {G : Set ℂ} {S : Set Four} {r d : ℝ}

def folded (a : Four) : Four := (a.1,(a.1.2,a.1.1))

/-- Two new marks strictly between the old ones in a single period. -/
def Nested (γ : ℝ → ℂ) (a b : Four) : Prop :=
  ∃ y z v w x u : ℝ, y < z ∧ z < v ∧ v < w ∧ w < x ∧ x < u ∧ u < y+1 ∧
    a = ((γ y,γ z),(γ w,γ x)) ∧ b = ((γ y,γ z),(γ v,γ u))

theorem nested_order {a b : Four} (h : Nested γ a b) : Ordered γ b := by
  obtain ⟨y,z,v,w,x,u,yz,zv,vw,wx,xu,uy,_,rfl⟩ := h
  exact ⟨y,z,v,u,yz,zv,by linarith,uy,rfl⟩

theorem protected_order (D : ChartData γ) {a : Four} (ha : Ordered γ a) :
    0 < separation a := by
  obtain ⟨y,z,w,x,yz,zw,wx,xy,rfl⟩ := ha
  simp only [separation,lt_min_iff,norm_pos_iff,sub_ne_zero]
  exact ⟨⟨D.inj y z yz (by linarith),D.inj y w (by linarith) (by linarith)⟩,
    ⟨D.inj y x (by linarith) xy,D.inj z w zw (by linarith)⟩,
    D.inj z x (by linarith) (by linarith),D.inj w x wx (by linarith)⟩

/-- The endpoints keep Y,Z and collapse the two other marks only at t=1. -/
theorem motion (D : ChartData γ) (ho : ∀ a ∈ S, Ordered γ a) :
    ∃ m : I × S → Four, Continuous m ∧ (∀ p, (m p).1 = p.2.val.1) ∧
      (∀ a, m (0,a) = a.val) ∧ (∀ a, m (1,a) = folded a.val) ∧
      ∀ p, p.1 ≠ 0 → p.1 ≠ 1 → Nested γ p.2.val (m p) := by
  obtain ⟨f,cf,h₀,h₁,ev,_⟩ := OrderedDeformation.contract_along D
  let l : I × S → I × Four := fun p => (p.1,rot p.2.val)
  let k : I × S → I × Four := fun p =>
    (unitInterval.symm p.1,rot (rot (rot p.2.val)))
  have cl : Continuous (fun p => f (l p)) := by
    apply cf.comp_continuous (continuous_fst.prodMk
      (continuous_rot.comp (continuous_subtype_val.comp continuous_snd)))
    exact fun p => ⟨mem_univ _,ordered_rot D (ho _ p.2.property)⟩
  have ck : Continuous (fun p => f (k p)) := by
    apply cf.comp_continuous ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (continuous_rot.comp (continuous_rot.comp (continuous_rot.comp
        (continuous_subtype_val.comp continuous_snd)))))
    exact fun p => ⟨mem_univ _,ordered_rot D (ordered_rot D
      (ordered_rot D (ho _ p.2.property)))⟩
  let m := fun p : I × S => (p.2.val.1, ((f (l p)).1.2, (f (k p)).1.2))
  have cm : Continuous m := (continuous_fst.comp (continuous_subtype_val.comp
    continuous_snd)).prodMk ((continuous_snd.comp (continuous_fst.comp cl)).prodMk
    (continuous_snd.comp (continuous_fst.comp ck)))
  refine ⟨m,cm,fun _ => rfl,?_,?_,?_⟩
  · intro a
    have e := ordered_rot D (ho _ a.property)
    simp only [m,l,k,unitInterval.symm_zero,h₀ _ e,h₁ _ (ordered_rot D (ordered_rot D e))]
    rfl
  · intro a
    have e := ordered_rot D (ho _ a.property)
    simp only [m,l,k,unitInterval.symm_one,h₁ _ e,h₀ _ (ordered_rot D (ordered_rot D e))]
    rfl
  rintro ⟨t,⟨a,ha⟩⟩ h₀' h₁'
  have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h => h₀' (Subtype.ext h.symm))
  have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => h₁' (Subtype.ext h))
  obtain ⟨y,z,w,x,yz,zw,wx,xy,rfl⟩ := ho a ha
  refine ⟨y,z,z+(1-(t:ℝ))*(w-z),w,x,x+(t:ℝ)*(y+1-x),yz,
    lt_add_of_pos_right _ (mul_pos (by linarith) (by linarith)),?_,wx,
    lt_add_of_pos_right _ (mul_pos ht (by linarith)),?_,rfl,?_⟩
  · nlinarith [mul_pos ht (sub_pos.mpr zw)]
  · nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr xy)]
  have e := ev (unitInterval.symm t) z w xy (by linarith)
  rw [D.periodic y, unitInterval.coe_symm_eq, sub_sub_cancel] at e
  simp only [m,l,k,rot,ev t x y zw (by linarith),e]


theorem must_hit {K : Type*} [MetricSpace K] [CompactSpace K]
    {f : K → ℂ} (ess : Essential (∅ : Set K) (fun x => bearing (f x)))
    {H : I × K → ℂ} (ch : Continuous H) (h₀ : ∀ x, H (0,x) = f x)
    {b : ℂ} (h₁ : ∀ x, H (1,x) = b) : ∃ p, H p = 0 := by
  by_contra! hn
  have e : Essential (∅ : Set K) (fun _ => bearing b) :=
    essential_homotopy ess (fun p => bearing (H p)) (continuous_bearing ch hn)
      0 1 (fun x => congrArg bearing (h₀ x)) (fun x => congrArg bearing (h₁ x))
      (fun _ _ h => h.elim)
  exact e ⟨fun _ => Complex.arg b, continuous_const,fun _ => rfl,fun _ h => h.elim⟩

abbrev Test := Four × I × I → ℂ

/-- One compact connected set handles two independent requests,
even when each request depends continuously on the placement. -/
def Answers (G : Set ℂ) (r : ℝ) (S : Set Four) (H : Test) : Prop :=
  ∃ (γ : ℝ → ℂ) (T : Set Four) (ε : ℝ), range γ = G ∧ Nonempty (ChartData γ) ∧
    0 < ε ∧ IsCompact T ∧ IsConnected T ∧
    (∀ b ∈ T, ε ≤ separation b ∧ PhysicalLevel.side b = r ∧
      (∃ a ∈ S, Nested γ a b) ∧ ∃ u v, H (b,u,v) = 0) ∧
    ForceComponent.Forces T (fun b u v => H (b,u,v) = 0)

theorem response (h : Turns G r d S)
    {F : Four → ℂ} (ne : ∀ a ∈ S, F a ≠ 0)
    (essential : Essential (∅ : Set S) (fun x => bearing (F x.val)))
    {H : Test} (ch : Continuous H)
    (h₀ : ∀ a ∈ S, ∀ u v, H (a,u,v) = F a)
    {w : ℂ} (h₁ : ∀ a ∈ S, ∀ u v, H (folded a,u,v) = w) (hw : w ≠ 0) :
    Answers G r S H := by
  obtain ⟨cs,_,⟨g,hg,⟨D⟩,ord⟩,mem,_⟩ := h
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp cs
  obtain ⟨m,cm,base,st,en,nest⟩ := motion D ord
  let A := {b ∈ range m | ∃ u v, H (b,u,v) = 0}
  have ca : IsCompact A := by
    let B := {p ∈ range m ×ˢ (univ : Set (I × I)) | H p = 0}
    have cb : IsCompact B := ((isCompact_range cm).prod isCompact_univ).inter_right
      (isClosed_eq ch continuous_const)
    have he : Prod.fst '' B = A := by
      ext b
      constructor
      · rintro ⟨⟨p,u,v⟩,⟨hp,e⟩,rfl⟩
        exact ⟨hp.1,u,v,e⟩
      · rintro ⟨hp,u,v,e⟩
        exact ⟨(b,u,v),⟨⟨hp,mem_univ _⟩,e⟩,rfl⟩
    rw [← he]
    exact cb.image continuous_fst
  have forced : ForceComponent.Forces A (fun b u v => H (b,u,v) = 0) := by
    intro f k cf ck
    have c : Continuous (fun p => H (m p,f (m p),k (m p))) :=
      ch.comp (cm.prodMk ((cf.comp cm).prodMk (ck.comp cm)))
    obtain ⟨p,e⟩ := must_hit essential c
      (fun x => by rw [st]; exact h₀ _ x.property _ _)
      (b := w) (fun x => by rw [en]; exact h₁ _ x.property _ _)
    exact ⟨m p,⟨mem_range_self _,_,_,e⟩,e⟩
  obtain ⟨T,sub,ct,kt,test⟩ := ForceComponent.component ca
    (R := fun b u v => H (b,u,v) = 0)
    (fun _ _ cf ck => ca.isClosed.inter (isClosed_eq
      (ch.comp (continuous_id.prodMk (cf.prodMk ck))) continuous_const)) forced
  have aux (b : Four) (hb : b ∈ T) :
      PhysicalLevel.side b = r ∧ ∃ a ∈ S, Nested g a b := by
    obtain ⟨⟨p,rfl⟩,u,v,e⟩ := sub hb
    refine ⟨?_,p.2.val,p.2.property,nest p ?_ ?_⟩
    · rw [PhysicalLevel.side,base]
      exact (mem _ p.2.property).2.2
    · intro h
      have hp : m p = p.2.val := by rw [← st p.2,← h]
      rw [hp,h₀ _ p.2.property] at e
      exact ne _ p.2.property e
    · intro h
      have hp : m p = folded p.2.val := by rw [← en p.2,← h]
      rw [hp,h₁ _ p.2.property] at e
      exact hw e
  have csep : Continuous separation := by unfold separation; fun_prop
  obtain ⟨b,hb,minb⟩ := ct.exists_isMinOn kt.nonempty csep.continuousOn
  obtain ⟨a,ha,hnest⟩ := (aux b hb).2
  exact ⟨g,T,separation b,hg,⟨D⟩,protected_order D (nested_order hnest),ct,kt,
    fun y hy => ⟨minb hy,(aux y hy).1,(aux y hy).2,(sub hy).2⟩,test⟩


open scoped ComplexConjugate

def q (b : Four) : ℂ := b.1.2 - b.1.1
def left (b : Four) : ℂ := b.1.1 - b.2.2
def right (b : Four) : ℂ := b.1.2 - b.2.1

def miss (a : ℂ) (b : Four) := (left b - a * q b) * conj (q b)

theorem factor {b : Four} (hb : Genuine G b) :
    err b * (‖q b‖:ℂ)^2 = -(miss Complex.I b * conj (miss (-Complex.I) b)) := by
  have e : err b = -((left b - Complex.I * q b) * conj (left b + Complex.I * q b)) := by
    rcases b with ⟨⟨Y,Z⟩,W,X⟩
    have e' : X + Z = W + Y := hb.2.2.2.2.1
    have hw : W = X+Z-Y := by rw [e']; ring
    subst W
    apply Complex.ext <;>
      simp only [err,dot,imbalance,firstDiag,secondDiag,left,q,Complex.sq_norm,
        Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
        Complex.conj_im,Complex.I_re,Complex.I_im] <;> ring
  rw [e,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  simp only [miss,map_mul,starRingEnd_apply,star_star,neg_mul,sub_neg_eq_add]
  ring

theorem bearing_product {x y z : ℂ} {s : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (e : z * (s:ℂ) = -(x * conj y)) :
    bearing z = Circle.exp π * bearing x / bearing y := by
  have rad (w : ℂ) : (‖w‖:ℂ) * (bearing w : ℂ) = w := Complex.norm_mul_exp_arg_mul_I _
  have h := congrArg norm e
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    Complex.norm_conj] at h
  apply Circle.ext
  apply mul_left_cancel₀ (show ((‖z‖:ℂ) * s) ≠ 0 from mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) (Complex.ofReal_ne_zero.mpr hs.ne'))
  have he : (‖z‖:ℂ) * s = (‖x‖:ℂ) * ‖y‖ := by exact_mod_cast h
  rw [mul_right_comm,rad,e,Circle.coe_div,Circle.coe_mul,Circle.coe_exp,
    Complex.exp_pi_mul_I,he,div_eq_mul_inv,← Circle.coe_inv,Circle.coe_inv_eq_conj]
  conv_lhs => rw [← rad x,← rad y,map_mul,Complex.conj_ofReal]
  ring


def Quarter (a : ℂ) : Prop := a = Complex.I ∨ a = -Complex.I

theorem direction (hn : ¬ HasCenteredSquare G) (h : Turns G r d S) (hr : 0 < r) :
    ∃ a, Quarter a ∧ (∀ b ∈ S, miss a b ≠ 0) ∧
      Essential (∅ : Set S) (fun x => bearing (miss a x.val)) := by
  obtain ⟨_,_,_,mem,ess⟩ := h
  have e (b : Four) (hb : b ∈ S) :
      err b * ((r^2:ℝ):ℂ) = -(miss Complex.I b * conj (miss (-Complex.I) b)) := by
    rw [Complex.ofReal_pow,← (mem b hb).2.2]
    exact factor (mem b hb).1
  have ne (b : Four) (hb : b ∈ S) :
      miss Complex.I b ≠ 0 ∧ miss (-Complex.I) b ≠ 0 := by
    have hne := mul_ne_zero (err_ne hn (mem b hb).1)
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr.ne'))
    rw [e b hb] at hne
    constructor <;> intro he <;> simp [he] at hne
  by_cases hp : Essential (∅ : Set S) (fun x => bearing (miss Complex.I x.val))
  · exact ⟨_,Or.inl rfl,fun b hb => (ne b hb).1,hp⟩
  refine ⟨_,Or.inr rfl,fun b hb => (ne b hb).2,?_⟩
  unfold Essential at hp
  obtain ⟨f,cf,hf,_⟩ := not_not.mp hp
  rintro ⟨g,cg,hg,_⟩
  refine ess ⟨fun x => π + f x - g x,(continuous_const.add cf).sub cg,?_,fun _ h => h.elim⟩
  intro x
  rw [Circle.exp_sub,Circle.exp_add,hf,hg]
  exact (bearing_product (pow_pos hr 2) (err_ne hn (mem _ x.property).1) (e _ x.property)).symm

def mix (b : Four) (c : ℂ) : ℂ := (1-c)*left b + c*right b

def test (a : ℂ) (C : I × I → ℂ) : Test := fun p =>
  (mix p.1 (C p.2) - a * q p.1) * conj (q p.1)

theorem arms_eq {b : Four} (hb : Genuine G b) : left b = right b := by
  unfold left right
  linear_combination -hb.2.2.2.2.1

theorem blends (h : Turns G r d S) (hr : 0 < r) {a : ℂ} (ha : Quarter a)
    (ne : ∀ b ∈ S, miss a b ≠ 0)
    (ess : Essential (∅ : Set S) (fun x => bearing (miss a x.val)))
    {C : I × I → ℂ} (cc : Continuous C) : Answers G r S (test a C) := by
  have ct : Continuous (test a C) := by
    unfold test mix left right q
    apply Continuous.mul (by fun_prop)
    exact Complex.continuous_conj.comp (by fun_prop)
  refine response h ne ess ct ?_ (w := -a * (r:ℂ)^2) ?_ ?_
  · intro b hb u v
    have eq := arms_eq (h.2.2.2.1 b hb).1
    simp only [test,mix,miss,← eq]
    ring
  · intro b hb u v
    have e : ‖q b‖ = r := (h.2.2.2.1 b hb).2.2
    have zero : left (folded b) = 0 := sub_self _
    have zero' : right (folded b) = 0 := sub_self _
    simp only [test,mix,zero,zero',mul_zero,add_zero,zero_sub,
      show q (folded b) = q b from rfl]
    rw [← e,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    ring
  · have nz : a ≠ 0 := by rcases ha with rfl|rfl <;> simp
    exact mul_ne_zero (neg_ne_zero.mpr nz) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))

/-- A single signed square prediction works for every complex coefficient
map. The connected responding set can depend on that map. -/
theorem square_or_simultaneous {Γ : Circle → ℂ} (hc : Continuous Γ)
    (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∃ S a, Turns (range Γ) r d S ∧ Quarter a ∧
      ∀ C : I × I → ℂ, Continuous C → Answers (range Γ) r S (test a C) := by
  by_cases hn : HasCenteredSquare (range Γ)
  · exact Or.inl hn
  obtain ⟨δ,hd,h⟩ := (square_or_turns hc hi).resolve_left hn
  refine Or.inr ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨d,hp,S,hs⟩ := h r hr
  obtain ⟨a,ha,n,e⟩ := direction hn hs hr.1
  exact ⟨d,hp,S,a,hs,ha,fun _ cc => blends hs hr.1 ha n e cc⟩


theorem diagonal_match {a : ℂ} (ha : Quarter a) {b : Four}
    (h : mix b ((1+a)/2) = a * q b) : secondDiag b = -a * firstDiag b := by
  unfold mix left right q at h
  unfold secondDiag firstDiag
  have e : a^2 = -1 := by rcases ha with rfl|rfl <;> simp [Complex.I_sq]
  linear_combination -(1+a)*h +
    ((b.1.2 - b.2.1 - (b.1.1 - b.2.2))/2 - (b.1.2 - b.1.1)) * e

theorem diagonals_zero {a : ℂ} (ha : Quarter a) {b : Four}
    (h : mix b ((1+a)/2) = a * q b) : err b = 0 := by
  have eq := diagonal_match ha h
  apply Complex.ext <;> simp only [err,dot,imbalance,eq,Complex.zero_re,Complex.zero_im]
  · rcases ha with rfl|rfl <;> simp <;> ring
  · rcases ha with rfl|rfl <;> simp

theorem midpoint_finish (D : ChartData γ) {a : ℂ} (ha : Quarter a)
    {b : Four} (ho : Ordered γ b) {c : ℂ} (h : mix b c = a * q b)
    (hd : defect b = 0) : HasCenteredSquare (range γ) := by
  have ge : Genuine (range γ) b := by
    have hm : b.2.2 + b.1.2 = b.2.1 + b.1.1 := by
      unfold defect at hd
      linear_combination hd
    obtain ⟨y,z,w,x,yz,zw,wx,xy,rfl⟩ := ho
    exact ⟨mem_range_self _,mem_range_self _,mem_range_self _,mem_range_self _,hm,
      D.inj y x (by linarith) xy,D.inj z w zw (by linarith)⟩
  by_contra hn
  apply err_ne hn ge
  apply diagonals_zero ha
  rw [← h]
  simp only [mix,arms_eq ge]
  ring

def tile (a : ℂ) (p : I × I) : ℂ :=
  (((p.1:ℝ):ℂ) * (1+a) + ((p.2:ℝ):ℂ) * (1-a))/2

/-- Different witnesses on one continuum. A common witness would finish. -/
def Sweep (G : Set ℂ) (r : ℝ) (S : Set Four) (a : ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ) (T : Set Four) (ε η : ℝ), range γ = G ∧ Nonempty (ChartData γ) ∧
    0 < ε ∧ 0 < η ∧ IsCompact T ∧ IsConnected T ∧
    (∀ b ∈ T, ε ≤ separation b ∧ PhysicalLevel.side b = r ∧ η ≤ ‖defect b‖ ∧
      (∃ x ∈ S, Nested γ x b) ∧ ∃ p : I × I, mix b (tile a p) = a * q b) ∧
    (∃ b ∈ T, left b = a * q b) ∧ (∃ b ∈ T, right b = a * q b) ∧
    (∃ b ∈ T, left b + right b = 2 * a * q b) ∧
    (∃ b ∈ T, secondDiag b = -a * firstDiag b ∧ err b = 0) ∧
    ForceComponent.Forces T (fun b u v => mix b (tile a (u,v)) = a * q b)


theorem sweep_of_answers (hn : ¬ HasCenteredSquare G) (hr : 0 < r) {a : ℂ}
    (ha : Quarter a) (h : Answers G r S (test a (tile a))) : Sweep G r S a := by
  obtain ⟨g,T,ε,hg,⟨D⟩,he,ct,kt,mem,force⟩ := h
  have unpack {b : Four} (hb : b ∈ T) {u v : I} (e : test a (tile a) (b,u,v) = 0) :
      mix b (tile a (u,v)) = a * q b := by
    have nq : q b ≠ 0 := norm_pos_iff.mp (show 0 < ‖q b‖ by
      rw [show ‖q b‖ = r from (mem b hb).2.1]; exact hr)
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by simpa using nq))
  have someTest (b : Four) (hb : b ∈ T) : ∃ p : I × I, mix b (tile a p) = a * q b := by
    obtain ⟨u,v,e⟩ := (mem b hb).2.2.2
    exact ⟨(u,v),unpack hb e⟩
  have ans : ForceComponent.Forces T (fun b u v => mix b (tile a (u,v)) = a * q b) := by
    intro f k cf ck
    obtain ⟨b,hb,e⟩ := force f k cf ck
    exact ⟨b,hb,unpack hb e⟩
  have point (u v : I) : ∃ b ∈ T, mix b (tile a (u,v)) = a * q b :=
    ans (fun _ => u) (fun _ => v) continuous_const continuous_const
  obtain ⟨b,hb,minb⟩ := ct.exists_isMinOn kt.nonempty continuous_defect.norm.continuousOn
  have pos : 0 < ‖defect b‖ := by
    apply norm_pos_iff.mpr
    intro e
    obtain ⟨x,_,hx⟩ := (mem b hb).2.2.1
    obtain ⟨_,hm⟩ := someTest b hb
    exact hn (hg ▸ midpoint_finish D ha (nested_order hx) hm e)
  refine ⟨g,T,ε,‖defect b‖,hg,⟨D⟩,he,pos,ct,kt,?_,?_,?_,?_,?_,ans⟩
  · intro y hy
    exact ⟨(mem y hy).1,(mem y hy).2.1,minb hy,(mem y hy).2.2.1,someTest y hy⟩
  · obtain ⟨y,hy,e⟩ := point 0 0
    exact ⟨y,hy,by simpa [mix,tile] using e⟩
  · obtain ⟨y,hy,e⟩ := point 1 1
    rw [show tile a (1,1) = 1 by simp [tile]] at e
    exact ⟨y,hy,by simpa [mix] using e⟩
  · let half : I := ⟨1/2,by constructor <;> norm_num⟩
    obtain ⟨y,hy,e⟩ := point half half
    have th : tile a (half,half) = 1/2 := by simp [tile,half]; ring
    rw [th,mix] at e
    exact ⟨y,hy,by linear_combination 2 * e⟩
  · obtain ⟨y,hy,e⟩ := point 1 0
    rw [show tile a (1,0) = (1+a)/2 by simp [tile]] at e
    exact ⟨y,hy,diagonal_match ha e,diagonals_zero ha e⟩

theorem square_or_sweep {Γ : Circle → ℂ} (hc : Continuous Γ)
    (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∃ S a, Turns (range Γ) r d S ∧ Quarter a ∧ Sweep (range Γ) r S a := by
  by_cases hn : HasCenteredSquare (range Γ)
  · exact Or.inl hn
  obtain ⟨δ,hd,h⟩ := (square_or_simultaneous hc hi).resolve_left hn
  refine Or.inr ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨d,hp,S,a,hs,ha,go⟩ := h r hr
  have ct : Continuous (tile a) := by unfold tile; fun_prop
  exact ⟨d,hp,S,a,hs,ha,sweep_of_answers hn hr.1 ha (go _ ct)⟩

/-- The polygon in the note answers even variable coefficient requests
on the tile while its selected midpoint defect stays constant. -/
def exampleMarks (c : ℂ) : Four :=
  ((⟨-c.re/4,0⟩,⟨1-c.re/4,0⟩),(⟨3/4,1+c.im/4⟩,⟨0,1+c.im/4⟩))

theorem example_identities (c : ℂ) :
    q (exampleMarks c) = 1 ∧ defect (exampleMarks c) = 1/4 ∧
    mix (exampleMarks c) c = -Complex.I * q (exampleMarks c) := by
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [q,mix,left,right,defect,exampleMarks] <;> ring

theorem example_separation {c : ℂ} (h : -(1/2:ℝ) ≤ c.im) :
    3/4 ≤ separation (exampleMarks c) := by
  have re (x y : ℂ) (e : 3/4 ≤ y.re - x.re) : 3/4 ≤ ‖x-y‖ := by
    have b := (neg_le_abs (x-y).re).trans (Complex.abs_re_le_norm (x-y))
    rw [Complex.sub_re] at b
    linarith
  have im (x y : ℂ) (e : 3/4 ≤ y.im - x.im) : 3/4 ≤ ‖x-y‖ := by
    have b := (neg_le_abs (x-y).im).trans (Complex.abs_im_le_norm (x-y))
    rw [Complex.sub_im] at b
    linarith
  simp only [separation,le_min_iff,exampleMarks]
  refine ⟨⟨re _ _ ?_,im _ _ ?_⟩,⟨im _ _ ?_,im _ _ ?_⟩,im _ _ ?_,?_⟩
  all_goals first | linarith | (rw [norm_sub_rev]; apply re; linarith)

end SquarePeg.ArcBalance
end
