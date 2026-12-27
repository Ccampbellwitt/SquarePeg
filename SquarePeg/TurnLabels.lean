import SquarePeg.ChartBundle
import SquarePeg.InvariantFour

/-!
# Real corner turns on cyclically ordered quadruples

The gap identity removes all parameter choices from a difference of
successive side lifts. Opposite sides of a parallelogram determine two
integer offsets. Rotation acts on the offset pair by a quarter turn.
On an invariant preconnected family this forces both offsets to vanish.
-/

noncomputable section
namespace SquarePeg.TurnLabels
open Set Real ChartBundle AlignedIncidence InvariantFour

variable {γ : ℝ → ℂ} {q : Four} {S : Set Four}

def Ordered (γ : ℝ → ℂ) (q : Four) : Prop :=
  ∃ a b d c : ℝ, a < b ∧ b < d ∧ d < c ∧ c < a+1 ∧
    q = ((γ a,γ b),(γ d,γ c))

def Midpoint (q : Four) : Prop := q.1.2 + q.2.2 - q.1.1 - q.2.1 = 0

def side (q : Four) : ℂ := q.1.2 - q.1.1

def chordLift (D : ChartData γ) (a b : ℝ) : ℝ := a + D.χ (γ a) (γ b)

/-- Signed turn in revolutions from AB to BD, including any whole turns. -/
def turn (D : ChartData γ) (q : Four) : ℝ :=
  D.χ q.1.2 q.2.1 - D.χ q.1.2 q.1.1 + 1/2

def offset (D : ChartData γ) (q : Four) : ℝ := turn D q + turn D (rot q) - 1/2

def labels (D : ChartData γ) (q : Four) : ℝ × ℝ := (offset D q, offset D (rot q))

theorem ordered_rot (D : ChartData γ) (hq : Ordered γ q) : Ordered γ (rot q) := by
  obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
  refine ⟨b,d,c,a+1,hbd,hdc,hca,by linarith,?_⟩
  rw [D.periodic a]
  rfl

theorem midpoint_rot (hm : Midpoint q) : Midpoint (rot q) := by
  unfold Midpoint at hm ⊢
  simp only [rot]
  linear_combination -hm

theorem side_ne (D : ChartData γ) (hq : Ordered γ q) : side q ≠ 0 := by
  obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
  exact sub_ne_zero.mpr (D.inj a b hab (by linarith)).symm

theorem continuous_turn (D : ChartData γ) : ContinuousOn (turn D) {q | Ordered γ q} := by
  let S := {p : Four | Ordered γ p}
  have out : ContinuousOn (fun p : Four => D.χ p.1.2 p.2.1) S := by
    refine D.χcont.comp (f := fun p : Four => (p.1.2,p.2.1)) (by fun_prop) ?_
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨D.ext_range (mem_range_self _),mem_range_self _, D.inj b d hbd (by linarith)⟩
  have back : ContinuousOn (fun p : Four => D.χ p.1.2 p.1.1) S := by
    refine D.χcont.comp (f := fun p : Four => (p.1.2,p.1.1)) (by fun_prop) ?_
    rintro _ ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩
    exact ⟨D.ext_range (mem_range_self _),mem_range_self _, (D.inj a b hab (by linarith)).symm⟩
  exact (out.sub back).add continuousOn_const

theorem continuous_offset (D : ChartData γ) :
    ContinuousOn (offset D) {q | Ordered γ q} :=
  ((continuous_turn D).add ((continuous_turn D).comp continuous_rot.continuousOn
    (fun _ h => ordered_rot D h))).sub continuousOn_const

theorem continuous_labels (D : ChartData γ) :
    ContinuousOn (labels D) {q | Ordered γ q} :=
  (continuous_offset D).prodMk ((continuous_offset D).comp continuous_rot.continuousOn
    (fun _ h => ordered_rot D h))

theorem exp_chordLift (D : ChartData γ) {a b : ℝ} (hab : a < b) (hba : b < a+1) :
    Circle.exp (2 * π * chordLift D a b) = bearing (γ b - γ a) := by
  rw [chordLift, add_comm, mul_add, Circle.exp_add,
    D.χlift _ (D.ext_range (mem_range_self a)) b (D.inj a b hab hba), D.param, div_mul_cancel]

theorem turn_eq (D : ChartData γ) {a b : ℝ} (hab : a < b) (hba : b < a+1)
    (d : ℝ) (C : ℂ) :
    turn D ((γ a,γ b),(γ d,C)) = chordLift D b d - chordLift D a b := by
  simp only [turn, chordLift]
  linarith only [D.gap_eq hab hba]

theorem offset_eq (D : ChartData γ) {a b d c : ℝ}
    (hab : a < b) (hbd : b < d) (hdc : d < c) (hca : c < a+1) :
    offset D ((γ a,γ b),(γ d,γ c)) = chordLift D d c - chordLift D a b - 1/2 := by
  simp only [offset,rot,turn,chordLift]
  linarith only [D.gap_eq hab (by linarith), D.gap_eq hbd (by linarith)]

theorem exp_turn (D : ChartData γ) (hq : Ordered γ q) :
    Circle.exp (2 * π * turn D q) = bearing (side (rot q)) / bearing (side q) := by
  obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
  rw [turn_eq D hab (by linarith), mul_sub, Circle.exp_sub,
    exp_chordLift D hbd (by linarith), exp_chordLift D hab (by linarith)]
  rfl

theorem sum_turns (D : ChartData γ) (hq : Ordered γ q) :
    turn D q + turn D (rot q) + turn D (rot (rot q)) + turn D (rot (rot (rot q))) = 1 := by
  obtain ⟨a,b,d,c,hab,hbd,hdc,hca,rfl⟩ := hq
  have h := D.gap_eq hca (by linarith)
  rw [D.periodic a] at h
  simp only [turn,rot]
  linarith only [D.gap_eq hab (by linarith), D.gap_eq hbd (by linarith),
    D.gap_eq hdc (by linarith), h]

theorem offset_opposite (D : ChartData γ) (hq : Ordered γ q) :
    offset D (rot (rot q)) = -offset D q := by
  unfold offset
  linarith only [sum_turns D hq]

theorem labels_rot (D : ChartData γ) (hq : Ordered γ q) :
    labels D (rot q) = ((labels D q).2, -(labels D q).1) :=
  Prod.ext rfl (offset_opposite D hq)

private theorem bearing_neg {z : ℂ} (hz : z ≠ 0) :
    bearing (-z) = Circle.exp π * bearing z := by
  have rad (u : ℂ) : (‖u‖ : ℂ) * (bearing u : ℂ) = u :=
    Complex.norm_mul_exp_arg_mul_I _
  apply Circle.ext
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [mul_neg, rad]
  simpa only [norm_neg] using rad (-z)

theorem offset_integer (D : ChartData γ) (hq : Ordered γ q) (hm : Midpoint q) :
    ∃ m : ℤ, offset D q = (m : ℝ) := by
  have hs : side (rot (rot q)) = -side q := by
    simp only [side,rot]
    unfold Midpoint at hm
    linear_combination hm
  have h : Circle.exp (2 * π * offset D q) = Circle.exp 0 := by
    rw [offset, mul_sub, mul_add, Circle.exp_sub, Circle.exp_add,
      exp_turn D hq, exp_turn D (ordered_rot D hq), hs, bearing_neg (side_ne D hq),
      show 2 * π * (1 / 2) = π by ring, Circle.exp_zero]
    rw [mul_comm (bearing (side (rot q)) / _), div_mul_div_cancel, mul_div_cancel_right, div_self']
  obtain ⟨m,hm'⟩ := Circle.exp_eq_exp.mp h
  refine ⟨m, ?_⟩
  apply mul_left_cancel₀ two_pi_pos.ne'
  linarith only [hm']

theorem labels_integer (D : ChartData γ) (hq : Ordered γ q) (hm : Midpoint q) :
    ∃ m n : ℤ, labels D q = ((m : ℝ), (n : ℝ)) := by
  obtain ⟨m, hm'⟩ := offset_integer D hq hm
  obtain ⟨n, hn'⟩ := offset_integer D (ordered_rot D hq) (midpoint_rot hm)
  exact ⟨m,n,Prod.ext hm' hn'⟩

/-- Two opposite points in a common preconnected set of parallelograms
already suffice to kill both offsets. -/
theorem labels_zero (D : ChartData γ) (hs : IsPreconnected S)
    (ho : ∀ p ∈ S, Ordered γ p) (hm : ∀ p ∈ S, Midpoint p)
    (hq : q ∈ S) (hopp : rot (rot q) ∈ S) : labels D q = (0,0) := by
  have c := (continuous_offset D).mono (show S ⊆ {p | Ordered γ p} from fun _ h => ho _ h)
  have e₀ := int_const_of_preconnected hs c
    (fun p hp => offset_integer D (ho p hp) (hm p hp)) hq hopp
  have c' : ContinuousOn (fun p => offset D (rot p)) S :=
    (continuous_offset D).comp continuous_rot.continuousOn (fun p h => ordered_rot D (ho p h))
  have e₁ := int_const_of_preconnected hs c'
    (fun p hp => offset_integer D (ordered_rot D (ho p hp)) (midpoint_rot (hm p hp))) hq hopp
  change offset D (rot q) = offset D (rot (rot (rot q))) at e₁
  refine Prod.ext ?_ ?_
  · change offset D q = 0
    linarith only [e₀, offset_opposite D (ho _ hq)]
  · change offset D (rot q) = 0
    linarith only [e₁, offset_opposite D (ordered_rot D (ho _ hq))]

open scoped ComplexConjugate

def sideDot (q : Four) : ℝ :=
  (side q).re * (side (rot q)).re + (side q).im * (side (rot q)).im

theorem sideDot_eq (D : ChartData γ) (hq : Ordered γ q) :
    sideDot q = ‖side q‖ * ‖side (rot q)‖ * Real.cos (2 * π * turn D q) := by
  have rad (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
  have h : side (rot q) * conj (side q) =
      ((‖side q‖ * ‖side (rot q)‖ : ℝ) : ℂ) * (Circle.exp (2 * π * turn D q) : ℂ) := by
    rw [exp_turn D hq, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
      Complex.ofReal_mul]
    conv_lhs => rw [← rad (side (rot q)), ← rad (side q)]
    rw [map_mul, Complex.conj_ofReal]
    ring
  have e := congrArg Complex.re h
  rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im] at e
  unfold sideDot
  linarith only [e]

/-- Inside the positive half-turn interval, a right angle has an exact
quarter turn. This implication uses the real lift, not just its residue. -/
theorem turn_quarter (D : ChartData γ) (hq : Ordered γ q)
    (h : turn D q ∈ Icc (0 : ℝ) (1/2)) (hp : sideDot q = 0) :
    turn D q = 1/4 := by
  rw [sideDot_eq D hq] at hp
  have hcos := (mul_eq_zero.mp hp).resolve_left
    (mul_ne_zero (norm_ne_zero_iff.mpr (side_ne D hq))
      (norm_ne_zero_iff.mpr (side_ne D (ordered_rot D hq))))
  have hmem : 2 * π * turn D q ∈ Icc 0 π :=
    ⟨mul_nonneg two_pi_pos.le h.1,
      by linarith only [mul_le_mul_of_nonneg_left h.2 two_pi_pos.le]⟩
  have hmid : π / 2 ∈ Icc (0 : ℝ) π := by constructor <;> linarith [pi_pos]
  have e := strictAntiOn_cos.injOn hmem hmid (hcos.trans cos_pi_div_two.symm)
  apply mul_left_cancel₀ two_pi_pos.ne'
  linarith only [e]

def Quarters (D : ChartData γ) (p : Four) : Prop :=
  turn D p = 1/4 ∧ turn D (rot p) = 1/4 ∧ turn D (rot (rot p)) = 1/4 ∧
    turn D (rot (rot (rot p))) = 1/4

theorem quarters_of_labels (D : ChartData γ) (hq : Ordered γ q)
    (hl : labels D q = (0,0)) (ht : turn D q = 1/4) : Quarters D q := by
  have h₀ : offset D q = 0 := congrArg Prod.fst hl
  have h₁ : offset D (rot q) = 0 := congrArg Prod.snd hl
  unfold offset at h₀ h₁
  refine ⟨ht,?_,?_,?_⟩ <;> linarith only [ht,h₀,h₁,sum_turns D hq]

/-- A rotation-invariant connected family contains a rectangle with
four exact quarter turns. Collinear configurations are allowed elsewhere. -/
theorem principal_rectangle (D : ChartData γ) (hs : IsConnected S)
    (ho : ∀ p ∈ S, Ordered γ p) (hm : ∀ p ∈ S, Midpoint p)
    (hr : ∀ p ∈ S, rot p ∈ S) :
    ∃ p ∈ S, sideDot p = 0 ∧ Quarters D p := by
  obtain ⟨x,hx⟩ := hs.nonempty
  have hl : ∀ p ∈ S, labels D p = (0,0) :=
    fun p hp => labels_zero D hs.isPreconnected ho hm hp (hr _ (hr _ hp))
  have hsum : turn D x + turn D (rot x) - 1/2 = 0 := congrArg Prod.fst (hl x hx)
  have ct : ContinuousOn (turn D) S := (continuous_turn D).mono (fun _ h => ho _ h)
  have ex : ∃ p ∈ S, turn D p = 1/4 := by
    rcases le_total (turn D x) (turn D (rot x)) with h | h
    · exact hs.isPreconnected.intermediate_value hx (hr _ hx) ct
        (show (1:ℝ)/4 ∈ Icc (turn D x) (turn D (rot x)) by
          constructor <;> linarith only [h,hsum])
    · exact hs.isPreconnected.intermediate_value (hr _ hx) hx ct
        (show (1:ℝ)/4 ∈ Icc (turn D (rot x)) (turn D x) by
          constructor <;> linarith only [h,hsum])
  obtain ⟨p,hp,ht⟩ := ex
  refine ⟨p,hp,?_,quarters_of_labels D (ho p hp) (hl p hp) ht⟩
  rw [sideDot_eq D (ho p hp), ht, show 2 * π * (1/4) = π/2 by ring,
    cos_pi_div_two, mul_zero]

/-- Excluding straight, equally directed corners throughout the family
forces every lifted turn into the positive half-turn interval. -/
theorem turn_in_half (D : ChartData γ) (hs : IsPreconnected S)
    (ho : ∀ p ∈ S, Ordered γ p) (hm : ∀ p ∈ S, Midpoint p)
    (hr : ∀ p ∈ S, rot p ∈ S)
    (hne : ∀ p ∈ S, bearing (side (rot p)) ≠ bearing (side p)) (hq : q ∈ S) :
    turn D q ∈ Ioo (0 : ℝ) (1/2) := by
  have hsum (p : Four) (hp : p ∈ S) : turn D p + turn D (rot p) - 1/2 = 0 :=
    congrArg Prod.fst (labels_zero D hs ho hm hp (hr _ (hr _ hp)))
  have ct : ContinuousOn (turn D) S := (continuous_turn D).mono (fun _ h => ho _ h)
  have pos (p : Four) (hp : p ∈ S) : 0 < turn D p := by
    by_contra! h
    obtain ⟨x,hx,hz⟩ := hs.intermediate_value hp (hr _ hp) ct
      (show (0:ℝ) ∈ Icc (turn D p) (turn D (rot p)) from
        ⟨h, by linarith only [h, hsum p hp]⟩)
    have ex := exp_turn D (ho x hx)
    rw [hz, mul_zero, Circle.exp_zero] at ex
    exact hne x hx (div_eq_one.mp ex.symm)
  exact ⟨pos q hq, by linarith only [hsum q hq, pos _ (hr _ hq)]⟩

/-- An exact half turn between the opposite edges sweeps every intervening
lift value on forward chords in the same parameter interval. Both endpoints
move affinely and no parameter gap is smaller than the shorter input gap. -/
theorem half_sweep (D : ChartData γ) {a b d c : ℝ}
    (hab : a < b) (hbd : b < d) (hdc : d < c) (hca : c < a+1)
    (hz : offset D ((γ a,γ b),(γ d,γ c)) = 0)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (1/2)) :
    ∃ x y : ℝ, x ∈ Icc a d ∧ y ∈ Icc b c ∧ min (b-a) (c-d) ≤ y-x ∧
      chordLift D x y = chordLift D a b + θ := by
  let x := fun t : ℝ => a + t * (d-a)
  let y := fun t : ℝ => b + t * (c-b)
  have bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      x t ∈ Icc a d ∧ y t ∈ Icc b c ∧ min (b-a) (c-d) ≤ y t - x t := by
    have had := sub_nonneg.mpr (hab.le.trans hbd.le)
    have hbc := sub_nonneg.mpr (hbd.le.trans hdc.le)
    have ht' := sub_nonneg.mpr ht.2
    unfold x y
    refine ⟨⟨le_add_of_nonneg_right (mul_nonneg ht.1 had),?_⟩,
      ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hbc),?_⟩,?_⟩
    · linarith only [mul_nonneg ht' had]
    · linarith only [mul_nonneg ht' hbc]
    · linarith only [mul_le_mul_of_nonneg_left (min_le_left (b-a) (c-d)) ht',
        mul_le_mul_of_nonneg_left (min_le_right (b-a) (c-d)) ht.1]
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := by unfold y; fun_prop
  have cp : ContinuousOn (fun t => chordLift D (x t) (y t)) (Icc (0 : ℝ) 1) := by
    refine cx.continuousOn.add (D.χcont.comp (f := fun t : ℝ => (γ (x t), γ (y t)))
      ((D.cont.comp cx).prodMk (D.cont.comp cy)).continuousOn ?_)
    intro t ht
    obtain ⟨hx,hy,hgap⟩ := bounds t ht
    have pos := lt_min (sub_pos.mpr hab) (sub_pos.mpr hdc)
    exact ⟨D.ext_range (mem_range_self _),mem_range_self _,
      D.inj (x t) (y t) (sub_pos.mp (pos.trans_le hgap)) (by linarith only [hx.1,hy.2,hca])⟩
  have bounds' : chordLift D a b + θ ∈
      Icc (chordLift D (x 0) (y 0)) (chordLift D (x 1) (y 1)) := by
    rw [offset_eq D hab hbd hdc hca] at hz
    simp only [x,y,zero_mul,add_zero,one_mul,add_sub_cancel]
    exact ⟨le_add_of_nonneg_right hθ.1, by linarith only [hz,hθ.2]⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one cp bounds'
  obtain ⟨hx,hy,hgap⟩ := bounds t ht
  exact ⟨x t,y t,hx,hy,hgap,he⟩

/-- The same arc realizes every unoriented direction. Equality of squared
bearings identifies the two choices of sign. -/
theorem direction_sweep (D : ChartData γ) {a b d c : ℝ}
    (hab : a < b) (hbd : b < d) (hdc : d < c) (hca : c < a+1)
    (hz : offset D ((γ a,γ b),(γ d,γ c)) = 0) (z : Circle) :
    ∃ x y : ℝ, x ∈ Icc a d ∧ y ∈ Icc b c ∧ min (b-a) (c-d) ≤ y-x ∧
      bearing (γ y - γ x) ^ 2 = z ^ 2 := by
  let r := Complex.arg (z : ℂ) / (2*π) - chordLift D a b
  let k : ℤ := ⌊2*r⌋
  let θ := r - (k : ℝ) / 2
  have h₀ : (k : ℝ) ≤ 2*r := Int.floor_le _
  have h₁ : 2*r < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have bound (x y : ℝ) (lo : y ≤ 2*x) (hi : 2*x < y+1) :
      x - y/2 ∈ Icc (0:ℝ) (1/2) := by
    constructor <;> linarith only [lo,hi]
  have hθ : θ ∈ Icc (0 : ℝ) (1/2) := bound r (k:ℝ) h₀ h₁
  obtain ⟨x,y,hx,hy,hgap,he⟩ := half_sweep D hab hbd hdc hca hz hθ
  have hxy : x < y := sub_pos.mp ((lt_min (sub_pos.mpr hab) (sub_pos.mpr hdc)).trans_le hgap)
  have hyx : y < x + 1 := by linarith only [hx.1,hy.2,hca]
  refine ⟨x,y,hx,hy,hgap,?_⟩
  rw [← exp_chordLift D hxy hyx, he, pow_two, ← Circle.exp_add, pow_two]
  have hzz : z * z = Circle.exp (Complex.arg (z : ℂ) + Complex.arg (z : ℂ)) := by
    rw [Circle.exp_add, Circle.exp_arg]
  rw [hzz]
  apply Circle.exp_eq_exp.mpr
  refine ⟨-k,?_⟩
  rw [Int.cast_neg]
  have e : 2*π*r = Complex.arg (z : ℂ) - 2*π*chordLift D a b := by
    unfold r
    rw [mul_sub, mul_div_cancel₀ _ two_pi_pos.ne']
  unfold θ
  linear_combination 2 * e

end SquarePeg.TurnLabels
end
