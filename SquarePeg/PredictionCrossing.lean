import SquarePeg.SheetSeparation

/-!
# A connected family of predicted corners crosses the chord between the marks

The boundary parameter correction in `chordPhase` restores the phase
removed by the calibrated sector chart. It cancels from differences
between the wall predictions, but is needed to identify a half turn with
a point of the open chord. The argument works on preconnected sets and
does not require a parametrization of a joining path.
-/

noncomputable section
namespace SquarePeg.PredictionCrossing
open Set Real SidePasting Transport Mirror AlignedIncidence Encounter
  PhaseHeightChart SheetSeparation ChartBundle
open scoped ComplexConjugate

variable {γ : ℝ → ℂ} {k : Sectors γ}

/-- Argument of the ratio (Z − γ x)/(Z − γ y), in turns. -/
def chordPhase (k : Sectors γ) (x y : ℝ) (Z : ℂ) : ℝ :=
  (k.ψ (γ x) Z + x) - (k.ψ (γ y) Z + y)

/-- The index of the unit phase interval centered at an integer.
An exact half turn belongs to the interval on its right. -/
def branch (k : Sectors γ) (x y : ℝ) (Z : ℂ) : ℤ :=
  ⌊chordPhase k x y Z + 1 / 2⌋

private theorem off_curve (x : ℝ) {Z : ℂ} (hz : 0 < k.ρ Z) : Z ≠ γ x := by
  rintro rfl
  exact hz.ne' ((k.boundary _).mpr (mem_range_self x))

private theorem exp_corrected (cal : SidePasting.Calibrated k) (x : ℝ)
    {Z : ℂ} (hz : 0 < k.ρ Z) :
    Circle.exp (2 * π * (k.ψ (γ x) Z + x)) = bearing (Z - γ x) := by
  rw [mul_add, Circle.exp_add,
    k.lift _ (mem_range_self x) Z hz.le (off_curve x hz).symm,
    cal.param, div_mul_cancel]

theorem exp_chordPhase (cal : SidePasting.Calibrated k) (x y : ℝ)
    {Z : ℂ} (hz : 0 < k.ρ Z) :
    Circle.exp (2 * π * chordPhase k x y Z) =
      bearing (Z - γ x) / bearing (Z - γ y) := by
  rw [chordPhase, mul_sub, Circle.exp_sub,
    exp_corrected cal x hz, exp_corrected cal y hz]

theorem continuousOn_chordPhase (k : Sectors γ) (x y : ℝ) :
    ContinuousOn (chordPhase k x y) {Z | 0 < k.ρ Z} := by
  have hc (a : ℝ) : ContinuousOn (fun Z => k.ψ (γ a) Z + a) {Z | 0 < k.ρ Z} := by
    have hp : Continuous (fun Z : ℂ => (γ a, Z)) :=
      continuous_const.prodMk continuous_id
    have hψ : ContinuousOn (fun Z => k.ψ (γ a) Z) {Z | 0 < k.ρ Z} :=
      k.cont.comp hp.continuousOn
        (fun Z hZ => ⟨mem_range_self a, le_of_lt hZ, (off_curve a (k := k) (Z := Z) hZ).symm⟩)
    exact hψ.add continuousOn_const
  exact (hc x).sub (hc y)

theorem spin_chordPhase (cal : SidePasting.Calibrated k) (x y : ℝ)
    {Z : ℂ} (hz : 0 < k.ρ Z) :
    Spin (cross (γ x) (γ y) Z) (chordPhase k x y Z) := by
  rw [chordPhase, sub_eq_add_neg]
  exact (Spin.of_bearing (exp_corrected cal x hz)).mul
    (Spin.of_bearing (exp_corrected cal y hz)).star

/-- A half turn reached at positive height puts the prediction strictly
between the two anchors. -/
theorem inside_of_chordPhase (cal : SidePasting.Calibrated k) {x y : ℝ}
    {Z : ℂ} (hz : 0 < k.ρ Z) {n : ℤ} (h : chordPhase k x y Z = 1 / 2 + n) :
    Inside (γ x) (γ y) Z := by
  apply inside_of_half (off_curve x hz) (off_curve y hz) (n := n)
  rw [← h]
  exact spin_chordPhase cal x y hz

theorem isPreconnected_inside (X Y : ℂ) : IsPreconnected {Z | Inside X Y Z} := by
  let f := fun t : ℝ => X + (t : ℂ) * (Y - X)
  have hc : Continuous f :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs : {Z | Inside X Y Z} = f '' Ioo 0 1 := by
    ext Z
    constructor <;> rintro ⟨t, ht, he⟩ <;> exact ⟨t, ht, he.symm⟩
  rw [hs]
  exact isPreconnected_Ioo.image f hc.continuousOn

private theorem spin_half_of_inside {X Y Z : ℂ} (h : Inside X Y Z) :
    Spin (cross X Y Z) (1 / 2) := by
  obtain ⟨t, ht, he⟩ := h
  have ha : Z - X = t * (Y - X) := by rw [he]; ring
  have hb : Z - Y = (t - 1) * (Y - X) := by rw [he]; ring
  have hc : cross X Y Z = ((t * (t - 1) * ‖Y - X‖ ^ 2 : ℝ) : ℂ) := by
    unfold cross
    rw [ha, hb, map_mul, mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [map_sub, Complex.conj_ofReal, map_one]
    push_cast
    ring
  have hn : t * (t - 1) * ‖Y - X‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht.1.le (sub_nonpos.mpr ht.2.le)) (sq_nonneg _)
  unfold Spin
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hn,
    show 2 * π * (1 / 2) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
  simp

/-- Distinct half-turn levels on an open chord have to lie in
different preconnected subsets of its positive-height part. -/
theorem chordPhase_const (cal : SidePasting.Calibrated k) {x y : ℝ}
    {S : Set ℂ} (hc : IsPreconnected S)
    (hi : ∀ Z ∈ S, Inside (γ x) (γ y) Z) (hp : ∀ Z ∈ S, 0 < k.ρ Z)
    {U V : ℂ} (hu : U ∈ S) (hv : V ∈ S) :
    chordPhase k x y U = chordPhase k x y V := by
  have hf : ContinuousOn (fun Z => chordPhase k x y Z - 1 / 2) S :=
    ((continuousOn_chordPhase k x y).mono (fun Z hZ => hp Z hZ)).sub continuousOn_const
  have hint (Z : ℂ) (hZ : Z ∈ S) : ∃ n : ℤ, chordPhase k x y Z - 1 / 2 = n := by
    have hn : cross (γ x) (γ y) Z ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (off_curve x (hp Z hZ)))
        ((map_ne_zero _).mpr (sub_ne_zero.mpr (off_curve y (hp Z hZ))))
    exact spin_unique hn (spin_chordPhase cal x y (hp Z hZ)) (spin_half_of_inside (hi Z hZ))
  have he : chordPhase k x y U - 1 / 2 = chordPhase k x y V - 1 / 2 :=
    int_const_of_preconnected hc hf hint hu hv
  linarith

/-- Every threshold between branch indices is hit, even if the
higher endpoint already lies on the open chord. -/
theorem exists_inside_of_threshold (cal : SidePasting.Calibrated k)
    {K : Set ℂ} (hc : IsPreconnected K) (hp : ∀ Z ∈ K, 0 < k.ρ Z)
    {U V : ℂ} (hu : U ∈ K) (hv : V ∈ K) {x y : ℝ} {n : ℤ}
    (lo : branch k x y U ≤ n) (hi : n < branch k x y V) :
    ∃ Z ∈ K, chordPhase k x y Z = 1 / 2 + n ∧ Inside (γ x) (γ y) Z := by
  have h₁ : (branch k x y U : ℝ) ≤ n := by exact_mod_cast lo
  have h₂ : (n : ℝ) + 1 ≤ branch k x y V := by
    exact_mod_cast (show n + 1 ≤ branch k x y V by omega)
  unfold branch at h₁ h₂
  have hmem : 1 / 2 + (n : ℝ) ∈ Icc (chordPhase k x y U) (chordPhase k x y V) := by
    constructor
    · linarith [Int.lt_floor_add_one (chordPhase k x y U + 1 / 2)]
    · linarith [Int.floor_le (chordPhase k x y V + 1 / 2)]
  obtain ⟨Z, hZ, he⟩ := hc.intermediate_value hu hv
    ((continuousOn_chordPhase k x y).mono (fun Z hZ => hp Z hZ)) hmem
  exact ⟨Z, hZ, he, inside_of_chordPhase cal (hp Z hZ) he⟩

variable {A : Reading} {a : Sectors A.γ} {b s d : ℝ} {T : Set Triple}

/-- The same family witnesses connectedness, positivity and both wall values. -/
theorem prediction_image (u : UnitPair A a b s d T) :
    IsPreconnected (predPoint A '' T) ∧
    (∀ Z ∈ predPoint A '' T, 0 < a.ρ Z) ∧
    P ∈ predPoint A '' T ∧ P * A.R ∈ predPoint A '' T := by
  refine ⟨u.parents.1.image _ continuous_predPoint.continuousOn, ?_,
    ⟨_, u.left, predPoint_left u⟩, ⟨_, u.right, predPoint_right u⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (u.parents.2 _ ht).2.2

/-- A difference in chord branch indices at the two wall predictions
forces a genuine triple of the given family to predict a chord point. -/
theorem exists_prediction_of_branch_ne (u : UnitPair A a b s d T)
    {x y : ℝ} (h : branch a x y P ≠ branch a x y (P * A.R)) :
    ∃ t ∈ T, Inside (A.γ x) (A.γ y) (predPoint A t) := by
  obtain ⟨hc, hp, hl, hr⟩ := prediction_image u
  rcases lt_or_gt_of_ne h with hlt | hgt
  · obtain ⟨_, ⟨t, ht, rfl⟩, _, hseg⟩ :=
      exists_inside_of_threshold u.calibrated hc hp hl hr le_rfl hlt
    exact ⟨t, ht, hseg⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, _, hseg⟩ :=
      exists_inside_of_threshold u.calibrated hc hp hr hl le_rfl hgt
    exact ⟨t, ht, hseg⟩

/-- A curve-free open chord crossed by the family has positive
height throughout, by continuity from the hit. -/
theorem chord_positive_of_clear (u : UnitPair A a b s d T) {x y : ℝ}
    (hne : branch a x y P ≠ branch a x y (P * A.R))
    (clear : ∀ Z, Inside (A.γ x) (A.γ y) Z → Z ∉ range A.γ) :
    ∀ Z, Inside (A.γ x) (A.γ y) Z → 0 < a.ρ Z := by
  obtain ⟨t, ht, hi⟩ := exists_prediction_of_branch_ne u hne
  have hp : 0 < a.ρ (predPoint A t) := (u.parents.2 _ ht).2.2
  intro Z hZ
  by_contra! hn
  obtain ⟨W, hw, he⟩ := (isPreconnected_inside (A.γ x) (A.γ y)).intermediate_value
    (show Z ∈ {W | Inside (A.γ x) (A.γ y) W} from hZ)
    (show predPoint A t ∈ {W | Inside (A.γ x) (A.γ y) W} from hi)
    a.cr.continuousOn (show (0 : ℝ) ∈ Icc (a.ρ Z) (a.ρ (predPoint A t)) from ⟨hn, hp.le⟩)
  exact clear W hw ((a.boundary W).mp he)

/-- On a curve-free open chord the family crosses at most one
distinct half-turn level, regardless of how many times it returns. -/
theorem branch_gap_le_one (u : UnitPair A a b s d T) {x y : ℝ}
    (clear : ∀ Z, Inside (A.γ x) (A.γ y) Z → Z ∉ range A.γ) :
    |branch a x y P - branch a x y (P * A.R)| ≤ 1 := by
  by_cases h : branch a x y P = branch a x y (P * A.R)
  · simp [h]
  have hpos := chord_positive_of_clear u h clear
  obtain ⟨hc, hp, hl, hr⟩ := prediction_image u
  have bound (U V : ℂ) (hu : U ∈ predPoint A '' T) (hv : V ∈ predPoint A '' T) :
      branch a x y V ≤ branch a x y U + 1 := by
    by_contra! hbig
    obtain ⟨Z, _, hz, iz⟩ := exists_inside_of_threshold u.calibrated hc hp hu hv le_rfl
      (show branch a x y U < branch a x y V by omega)
    obtain ⟨W, _, hw, iw⟩ := exists_inside_of_threshold u.calibrated hc hp hu hv
      (show branch a x y U ≤ branch a x y U + 1 by omega) hbig
    have he := chordPhase_const u.calibrated (x := x) (y := y)
      (isPreconnected_inside (A.γ x) (A.γ y))
      (fun _ hi => hi) (fun Z hi => hpos Z hi) (U := Z) (V := W) iz iw
    push_cast at hw
    linarith
  exact abs_le.mpr ⟨by linarith [bound _ _ hl hr], by linarith [bound _ _ hr hl]⟩

/-- Exchanging the roles of anchors and predictions preserves the
difference of the two phase readings. -/
theorem chordPhase_sub (u : UnitPair A a b s d T) (x y : ℝ) :
    chordPhase a x y P - chordPhase a x y (P * A.R) = A.φ x - A.φ y := by
  obtain ⟨j, hj⟩ := phi_eq_psi_sub_add_int u
  rw [hj x, hj y]
  unfold chordPhase
  ring

/-- The original nonzero turn is exactly the signed number of branch
thresholds crossed between the two wall predictions. -/
theorem marks_turn (u : UnitPair A a b s d T) :
    ∃ n : ℤ, n ≠ 0 ∧
      chordPhase a A.r A.c P - chordPhase a A.r A.c (P * A.R) = n ∧
      branch a A.r A.c P - branch a A.r A.c (P * A.R) = n := by
  obtain ⟨n, hn, he⟩ := A.turn
  have h := (chordPhase_sub u A.r A.c).trans he
  refine ⟨n, hn, h, ?_⟩
  unfold branch
  rw [show chordPhase a A.r A.c P + 1 / 2 =
        chordPhase a A.r A.c (P * A.R) + 1 / 2 + n by linarith,
      Int.floor_add_intCast]
  omega

/-- Every UnitPair has an actual prediction in the open chord R to i. -/
theorem exists_prediction_between_marks (u : UnitPair A a b s d T) :
    ∃ t ∈ T, Inside A.R Complex.I (predPoint A t) := by
  obtain ⟨n, hn, _, he⟩ := marks_turn u
  have hne : branch a A.r A.c P ≠ branch a A.r A.c (P * A.R) := by
    intro h
    exact hn (he.symm.trans (sub_eq_zero.mpr h))
  simpa only [A.data.atR, A.data.atC] using exists_prediction_of_branch_ne u hne

end SquarePeg.PredictionCrossing
end
