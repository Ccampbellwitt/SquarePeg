import SquarePeg.CenteredChords
import SquarePeg.ProtectedMidpoint

/-!
# The centered-perpendicular configuration space and its sign dichotomy

A point of `Config γ c` is a triple `(Z, V, W)` where `Z ± V` and
`Z ± W` lie on the curve, `W` is a positive real multiple of `iV`
(so the two diagonals are perpendicular, share the midpoint `Z`, and
are positively oriented), and both half-diagonals have length at
least `c`.  The `imbalance` is `‖W‖ - ‖V‖`; it vanishes exactly at a
square.  The quarter-turn `step` sends `(Z, V, W)` to `(Z, W, -V)`
and negates the imbalance.

This module records, in Lean, exactly what the "connected family
with a sign reversal" route (route (2) of the roadmap) does and does
not give:

* a connected subset of `Config γ c` containing both signs of the
  imbalance contains a square (`square_of_sign_reversal`);
* in particular a connected subset containing a point and its
  quarter-turn step contains a square
  (`square_of_step_mem_connected`);
* `Config γ c` is nonempty for some `c > 0`, with both signs
  realized unless a square already exists
  (`square_or_both_signs`);
* `Config γ c` is compact (`isCompact_config`), and under square
  exclusion the imbalance is bounded away from zero on it
  (`exists_abs_imbalance_gap_of_no_square`);
* under square exclusion the imbalance never vanishes on
  `Config γ c`, so the configuration space splits into the two
  relatively open sign classes, which the quarter-turn exchanges
  (`sign_partition_of_no_square`).

The last point is the obstruction: pure topology of
`(Config γ c, step, imbalance)` permits the sign partition (a
two-point model with the two points exchanged already satisfies
every formal property above), so ruling the partition out — which
is what a sign reversal in one connected family amounts to —
requires genuine Jordan-curve input beyond the configuration-space
formalism.  Nothing here closes C4 or ROOT.
-/

noncomputable section
namespace SquarePeg.CenteredComponent

open Set

/-- Centered perpendicular configurations `(Z, V, W)` with a positive
length floor `c` on both half-diagonals. -/
def Config (γ : Circle → ℂ) (c : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {p | c ≤ ‖p.2.1‖ ∧ c ≤ ‖p.2.2‖ ∧
    (∃ r : ℝ, 0 < r ∧ p.2.2 = (r : ℂ) * Complex.I * p.2.1) ∧
    p.1 + p.2.1 ∈ range γ ∧ p.1 - p.2.1 ∈ range γ ∧
    p.1 + p.2.2 ∈ range γ ∧ p.1 - p.2.2 ∈ range γ}

/-- Signed length difference of the two half-diagonals. -/
def imbalance (p : ℂ × ℂ × ℂ) : ℝ := ‖p.2.2‖ - ‖p.2.1‖

/-- The quarter-turn step: the second diagonal becomes the first, and
the first, negated, becomes the second. -/
def step (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (p.1, p.2.2, -p.2.1)

theorem imbalance_step (p : ℂ × ℂ × ℂ) :
    imbalance (step p) = -imbalance p := by
  simp [imbalance, step]

theorem continuous_imbalance : Continuous imbalance := by
  unfold imbalance
  exact (continuous_norm.comp (continuous_snd.comp continuous_snd)).sub
    (continuous_norm.comp (continuous_fst.comp continuous_snd))

theorem step_mem_config {γ : Circle → ℂ} {c : ℝ} {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Config γ c) : step p ∈ Config γ c := by
  obtain ⟨hV, hW, ⟨r, hr, hWr⟩, h1, h2, h3, h4⟩ := hp
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨hW, by simpa [step] using hV, ⟨r⁻¹, inv_pos.mpr hr, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show -p.2.1 = ((r⁻¹ : ℝ) : ℂ) * Complex.I * p.2.2
    rw [hWr]
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_mul_I]
  · simpa [step] using h3
  · simpa [step] using h4
  · simpa [step] using h2
  · simpa [step] using h1

/-- A centered perpendicular configuration with zero imbalance is a
square: the ratio `r` is forced to `1`. -/
theorem square_of_imbalance_eq_zero {γ : Circle → ℂ} {c : ℝ} (hc : 0 < c)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ Config γ c) (h0 : imbalance p = 0) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  obtain ⟨hV, -, ⟨r, hr, hWr⟩, h1, h2, h3, h4⟩ := hp
  have hVpos : 0 < ‖p.2.1‖ := lt_of_lt_of_le hc hV
  have hVne : p.2.1 ≠ 0 := norm_pos_iff.mp hVpos
  have hnorm : ‖p.2.2‖ = r * ‖p.2.1‖ := by
    rw [hWr]
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_one]
  have heq : ‖p.2.2‖ = ‖p.2.1‖ := by
    have := h0
    unfold imbalance at this
    linarith
  have hr1 : r = 1 := by
    rw [hnorm] at heq
    exact mul_right_cancel₀ hVpos.ne' (by rw [one_mul]; exact heq)
  have hWi : p.2.2 = Complex.I * p.2.1 := by
    rw [hWr, hr1]
    simp
  refine ⟨p.1, p.2.1, hVne, h1, ?_, h2, ?_⟩
  · rw [← hWi]; exact h3
  · have : p.1 - Complex.I * p.2.1 = p.1 - p.2.2 := by rw [hWi]
    rw [this]; exact h4

/-- Route (2) finish: one connected family of centered perpendicular
configurations at a positive length floor, containing both signs of
the imbalance, contains a square. -/
theorem square_of_sign_reversal {γ : Circle → ℂ} {c : ℝ} (hc : 0 < c)
    {S : Set (ℂ × ℂ × ℂ)} (hS : IsConnected S) (hsub : S ⊆ Config γ c)
    {p q : ℂ × ℂ × ℂ} (hp : p ∈ S) (hq : q ∈ S)
    (hpos : 0 < imbalance p) (hneg : imbalance q < 0) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  have hmem : (0 : ℝ) ∈ Set.Icc (imbalance q) (imbalance p) :=
    ⟨le_of_lt hneg, le_of_lt hpos⟩
  obtain ⟨s, hsS, hs0⟩ :=
    hS.isPreconnected.intermediate_value hq hp
      continuous_imbalance.continuousOn hmem
  exact square_of_imbalance_eq_zero hc (hsub hsS) hs0

/-- A connected family containing a configuration and its quarter-turn
step contains a square.  In particular an invariant component of
`Config γ c` would close route (2) — but see
`sign_partition_of_no_square` for why invariance cannot come from
the configuration-space formalism alone. -/
theorem square_of_step_mem_connected {γ : Circle → ℂ} {c : ℝ} (hc : 0 < c)
    {S : Set (ℂ × ℂ × ℂ)} (hS : IsConnected S) (hsub : S ⊆ Config γ c)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ S) (hstep : step p ∈ S) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  rcases lt_trichotomy (imbalance p) 0 with h | h | h
  · exact square_of_sign_reversal hc hS hsub hstep hp
      (by rw [imbalance_step]; linarith) h
  · exact square_of_imbalance_eq_zero hc (hsub hp) h
  · exact square_of_sign_reversal hc hS hsub hp hstep h
      (by rw [imbalance_step]; linarith)

/-- The centered rhombus on every Jordan curve supplies a nonempty
configuration space at some positive floor, with nonnegative
imbalance. -/
theorem exists_config_nonneg {γ : Circle → ℂ} (hγ : Continuous γ)
    (hin : Function.Injective γ) :
    ∃ c : ℝ, 0 < c ∧ ∃ p ∈ Config γ c, 0 ≤ imbalance p := by
  obtain ⟨Z, V, r, hV, hr, hm1, hm2, hm3, hm4⟩ :=
    SquarePeg.Bisector.centered_rhombus hγ hin
  have hVpos : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hnorm : ‖(r : ℂ) * Complex.I * V‖ = r * ‖V‖ := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans zero_le_one hr), mul_one]
  refine ⟨‖V‖, hVpos, (Z, V, (r : ℂ) * Complex.I * V), ?_, ?_⟩
  · refine ⟨le_refl _, ?_, ⟨r, lt_of_lt_of_le one_pos hr, rfl⟩, ?_, ?_, ?_, ?_⟩
    · show ‖V‖ ≤ ‖(r : ℂ) * Complex.I * V‖
      rw [hnorm]
      nlinarith [hVpos, hr]
    · simpa [add_comm] using hm2
    · simpa [sub_eq_add_neg] using hm1
    · exact hm4
    · exact hm3
  · show 0 ≤ imbalance (Z, V, (r : ℂ) * Complex.I * V)
    unfold imbalance
    show 0 ≤ ‖(r : ℂ) * Complex.I * V‖ - ‖V‖
    rw [hnorm]
    nlinarith [hVpos, hr]

/-- Either a square exists, or at some positive floor both signs of
the imbalance are realized in the configuration space.  The two
signs are related by the quarter-turn step; what is missing for
route (2) is a connection between them inside one connected family. -/
theorem square_or_both_signs {γ : Circle → ℂ} (hγ : Continuous γ)
    (hin : Function.Injective γ) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) ∨
      ∃ c : ℝ, 0 < c ∧ (∃ p ∈ Config γ c, 0 < imbalance p) ∧
        (∃ q ∈ Config γ c, imbalance q < 0) := by
  obtain ⟨c, hc, p, hp, hnn⟩ := exists_config_nonneg hγ hin
  rcases eq_or_lt_of_le hnn with h | h
  · exact Or.inl (square_of_imbalance_eq_zero hc hp h.symm)
  · exact Or.inr ⟨c, hc, ⟨p, hp, h⟩, step p, step_mem_config hp,
      by rw [imbalance_step]; linarith⟩


/-- At a positive floor the ratio condition can be written without
division, as a single polynomial equation. -/
theorem config_eq_closed {γ : Circle → ℂ} {c : ℝ} (hc : 0 < c) :
    Config γ c = {p : ℂ × ℂ × ℂ | c ≤ ‖p.2.1‖ ∧ c ≤ ‖p.2.2‖ ∧
      (‖p.2.1‖ : ℂ) * p.2.2 = (‖p.2.2‖ : ℂ) * Complex.I * p.2.1 ∧
      p.1 + p.2.1 ∈ range γ ∧ p.1 - p.2.1 ∈ range γ ∧
      p.1 + p.2.2 ∈ range γ ∧ p.1 - p.2.2 ∈ range γ} := by
  ext p
  constructor
  · rintro ⟨hV, hW, ⟨r, hr, hWr⟩, h1, h2, h3, h4⟩
    have hnorm : ‖p.2.2‖ = r * ‖p.2.1‖ := by
      rw [hWr]
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, mul_one]
    refine ⟨hV, hW, ?_, h1, h2, h3, h4⟩
    rw [hnorm, hWr]
    push_cast
    ring
  · rintro ⟨hV, hW, heq, h1, h2, h3, h4⟩
    have hVpos : 0 < ‖p.2.1‖ := lt_of_lt_of_le hc hV
    have hWpos : 0 < ‖p.2.2‖ := lt_of_lt_of_le hc hW
    refine ⟨hV, hW, ⟨‖p.2.2‖ / ‖p.2.1‖, div_pos hWpos hVpos, ?_⟩, h1, h2, h3, h4⟩
    have hVne : (‖p.2.1‖ : ℂ) ≠ 0 := by
      exact_mod_cast hVpos.ne'
    apply mul_left_cancel₀ hVne
    rw [heq]
    push_cast
    field_simp

theorem isClosed_config {γ : Circle → ℂ} (hγ : Continuous γ)
    {c : ℝ} (hc : 0 < c) : IsClosed (Config γ c) := by
  rw [config_eq_closed hc]
  have hrange : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hV : Continuous (fun p : ℂ × ℂ × ℂ => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hW : Continuous (fun p : ℂ × ℂ × ℂ => p.2.2) :=
    continuous_snd.comp continuous_snd
  simp only [setOf_and]
  refine (isClosed_le continuous_const hV.norm).inter
    ((isClosed_le continuous_const hW.norm).inter
    ((isClosed_eq ((Complex.continuous_ofReal.comp hV.norm).mul hW)
      (((Complex.continuous_ofReal.comp hW.norm).mul continuous_const).mul hV)).inter
    ((hrange.preimage (continuous_fst.add hV)).inter
    ((hrange.preimage (continuous_fst.sub hV)).inter
    ((hrange.preimage (continuous_fst.add hW)).inter
    (hrange.preimage (continuous_fst.sub hW)))))))

/-- The configuration space at a positive floor is compact: it is
closed and all three coordinates are averages/differences of points
of the compact curve. -/
theorem isCompact_config {γ : Circle → ℂ} (hγ : Continuous γ)
    {c : ℝ} (hc : 0 < c) : IsCompact (Config γ c) := by
  obtain ⟨M, hM⟩ := (isCompact_range hγ).isBounded.subset_closedBall (0 : ℂ)
  have hbound : ∀ z ∈ range γ, ‖z‖ ≤ M := by
    intro z hz
    have := hM hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have hsub : Config γ c ⊆ Metric.closedBall (0 : ℂ) M ×ˢ
      (Metric.closedBall (0 : ℂ) M ×ˢ Metric.closedBall (0 : ℂ) M) := by
    rintro p ⟨-, -, -, h1, h2, h3, h4⟩
    have hZ : ‖p.1‖ ≤ M := by
      have key : 2 * ‖p.1‖ ≤ 2 * M := by
        calc 2 * ‖p.1‖ = ‖(p.1 + p.2.1) + (p.1 - p.2.1)‖ := by
              rw [show (p.1 + p.2.1) + (p.1 - p.2.1) = 2 * p.1 from by ring]
              simp [norm_mul]
          _ ≤ ‖p.1 + p.2.1‖ + ‖p.1 - p.2.1‖ := norm_add_le _ _
          _ ≤ M + M := add_le_add (hbound _ h1) (hbound _ h2)
          _ = 2 * M := by ring
      linarith
    have hV : ‖p.2.1‖ ≤ M := by
      have key : 2 * ‖p.2.1‖ ≤ 2 * M := by
        calc 2 * ‖p.2.1‖ = ‖(p.1 + p.2.1) - (p.1 - p.2.1)‖ := by
              rw [show (p.1 + p.2.1) - (p.1 - p.2.1) = 2 * p.2.1 from by ring]
              simp [norm_mul]
          _ ≤ ‖p.1 + p.2.1‖ + ‖p.1 - p.2.1‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbound _ h1) (hbound _ h2)
          _ = 2 * M := by ring
      linarith
    have hW : ‖p.2.2‖ ≤ M := by
      have key : 2 * ‖p.2.2‖ ≤ 2 * M := by
        calc 2 * ‖p.2.2‖ = ‖(p.1 + p.2.2) - (p.1 - p.2.2)‖ := by
              rw [show (p.1 + p.2.2) - (p.1 - p.2.2) = 2 * p.2.2 from by ring]
              simp [norm_mul]
          _ ≤ ‖p.1 + p.2.2‖ + ‖p.1 - p.2.2‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hbound _ h3) (hbound _ h4)
          _ = 2 * M := by ring
      linarith
    exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hZ,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using hV,
      by simpa [Metric.mem_closedBall, dist_eq_norm] using hW⟩
  exact ((isCompact_closedBall (0 : ℂ) M).prod
    ((isCompact_closedBall (0 : ℂ) M).prod
      (isCompact_closedBall (0 : ℂ) M))).of_isClosed_subset
    (isClosed_config hγ hc) hsub

/-- Quantitative form of the dichotomy: under square exclusion, at a
fixed positive floor the imbalance of a centered perpendicular pair
is bounded away from zero.  Centered pairs with length ratio
tending to `1` at a fixed positive scale would force a square;
shrinking-scale pairs are not covered. -/
theorem exists_abs_imbalance_gap_of_no_square {γ : Circle → ℂ}
    (hγ : Continuous γ) {c : ℝ} (hc : 0 < c)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Config γ c, ε ≤ |imbalance p| := by
  by_cases hne : (Config γ c).Nonempty
  · obtain ⟨a, ha, hmin⟩ := (isCompact_config hγ hc).exists_isMinOn hne
      (continuous_abs.comp continuous_imbalance).continuousOn
    have hapos : 0 < |imbalance a| :=
      abs_pos.mpr (fun h0 => miss (square_of_imbalance_eq_zero hc ha h0))
    exact ⟨|imbalance a|, hapos, fun p hp => hmin hp⟩
  · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩

/-- Under square exclusion, the imbalance never vanishes on
`Config γ c`; the configuration space is the disjoint union of its
two relatively open sign classes, and the quarter-turn exchanges
them.  Hence no connected subset meets both signs, and no component
is step-invariant: component invariance for the centered locus is
exactly as strong as the square it would produce, and cannot be
extracted from `(Config, step, imbalance)` topology alone. -/
theorem sign_partition_of_no_square {γ : Circle → ℂ} {c : ℝ} (hc : 0 < c)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ)) :
    (∀ p ∈ Config γ c, imbalance p ≠ 0) ∧
    Config γ c = {p ∈ Config γ c | 0 < imbalance p} ∪
      {p ∈ Config γ c | imbalance p < 0} ∧
    Disjoint {p ∈ Config γ c | 0 < imbalance p}
      {p ∈ Config γ c | imbalance p < 0} ∧
    (∀ p ∈ Config γ c, step p ∈ Config γ c ∧
      imbalance (step p) = -imbalance p) ∧
    (∃ U : Set (ℂ × ℂ × ℂ), IsOpen U ∧
      {p ∈ Config γ c | 0 < imbalance p} = Config γ c ∩ U) ∧
    (∃ U : Set (ℂ × ℂ × ℂ), IsOpen U ∧
      {p ∈ Config γ c | imbalance p < 0} = Config γ c ∩ U) := by
  have hne : ∀ p ∈ Config γ c, imbalance p ≠ 0 := by
    intro p hp h0
    exact miss (square_of_imbalance_eq_zero hc hp h0)
  refine ⟨hne, ?_, ?_, fun p hp => ⟨step_mem_config hp, imbalance_step p⟩,
    ⟨imbalance ⁻¹' Set.Ioi 0, isOpen_lt continuous_const continuous_imbalance, ?_⟩,
    ⟨imbalance ⁻¹' Set.Iio 0, isOpen_lt continuous_imbalance continuous_const, ?_⟩⟩
  · ext p
    simp only [mem_union, mem_setOf_eq]
    constructor
    · intro hp
      rcases lt_trichotomy (imbalance p) 0 with h | h | h
      · exact Or.inr ⟨hp, h⟩
      · exact absurd h (hne p hp)
      · exact Or.inl ⟨hp, h⟩
    · rintro (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp
  · rw [Set.disjoint_left]
    rintro p ⟨-, hpos⟩ ⟨-, hneg⟩
    linarith
  · ext p
    simp [Set.mem_inter_iff, and_comm]
  · ext p
    simp [Set.mem_inter_iff, and_comm]

end SquarePeg.CenteredComponent
end
