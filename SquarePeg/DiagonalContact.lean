import SquarePeg.C4Realization

/-!
# Upgrading the diagonal contact: continuum, extremal contacts,
# and the parity obstruction

`C4Realization.separates_diagonal_contact` samples the
short-return barrier with a single test segment and produces
one diagonal contact.  This module records what the barrier
actually gives before that sampling, and what it does not.

1. **The contact is already a continuum.**  `Separates` supplies
   a compact connected barrier `K` every point of which is a
   `Return`, i.e. one of four arc types (`Contact` below:
   two testing arcs, each with and without the mirror swap).
   The norm image of `K` is a full interval `[m, M]` with
   `0 < m`, so contacts occur at every radius in between
   (`separates_contact_continuum`, `separates_norm_interval`).
   Every test path from `0` to `i` in the disk meets a contact
   (`separates_path_contact`).

2. **Segment contacts have extremal representatives.**  The set
   of parameters `t ∈ [0,1]` with `t·i ∈ K` is compact and
   nonempty, so its minimum and maximum are attained, are
   positive, and each gives a diagonal contact of the four
   types (`separates_segment_contact_extremal`).  There is no
   escape `t → 0` for a fixed barrier.

3. **Parity/degree of segment contacts is not forced by
   `Blocks` + compact + connected.**  A single horizontal chord
   blocks `0 → i` in the disk and meets the imaginary segment
   once; two chords joined by a vertical connector block and
   meet it exactly twice (`blocks_contact_parity_not_forced`).
   These are abstract `Blocks`-level countermodels, not claimed
   to be `Return`-realizable: any parity/degree upgrade must use
   the `Mark`/`swap` arc structure, not barrier topology alone.
   In particular the segment contact set need not be a
   continuum.

4. **Label cover and selector-state dichotomy.**  Under
   `UnitPair` endpoint values the four closed-arc label sets
   are compact, cover `K`, and under `NoExtra` the direct
   labels are disjoint and the swap labels are disjoint: a
   direct--direct interface would be a quarter-turn pair
   `γ y' = i·γ y`, exactly what `NoExtra` forbids.
   Connectedness then gives: either `K` carries a single label
   (constant selector state), or there is a direct--swap
   interface unwinding to a reflection relation between curve
   points in the testing arcs
   (`separates_label_dichotomy`).  The parent-producing
   interfaces are precisely the ones `NoExtra` kills, so this
   is a named case split of the barrier branch, not descent.

5. **Bearing dichotomy.**  Either the barrier attains unit
   norm, or it has returns in every direction
   (`separates_bearing_surjective_or_unit`, ray--arc--segment
   test path above the barrier's maximum norm).  A continuum
   statement, not a winding number: chord and circle blockers
   show no degree is forced.

C4/ROOT remain open.  Nothing here excludes the barrier,
realizes `H_cyc`, or gives a square.
-/

noncomputable section
namespace SquarePeg.DiagonalContact
open Set Real Transport Mirror Encounter SidePasting AlignedIncidence
open scoped ComplexConjugate unitInterval

/-- The four contact types of a return point, with the norm
equation of `Mark` dropped (it is implied by the equalities):
two testing arcs, each with and without the mirror swap. -/
def Contact (A : Reading) (b s : ℝ) (x : ℂ) : Prop :=
  (∃ y ∈ Ioo b A.r, x = P * A.γ y) ∨
  (∃ y ∈ Ioo A.c s, x = conj P * A.γ y) ∨
  (∃ y ∈ Ioo b A.r, swap A.R x = P * A.γ y) ∨
  (∃ y ∈ Ioo A.c s, swap A.R x = conj P * A.γ y)

theorem mark_iff {A : Reading} {b s : ℝ} {x : ℂ} :
    Mark A b s x ↔
      (∃ y ∈ Ioo b A.r, x = P * A.γ y) ∨
        (∃ y ∈ Ioo A.c s, x = conj P * A.γ y) := by
  constructor
  · rintro ⟨y, -, hy⟩
    rcases hy with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨y, by rw [norm_mul, P_norm], Or.inl ⟨hy, rfl⟩⟩
    · exact ⟨y, by rw [norm_mul, RCLike.norm_conj, P_norm],
        Or.inr ⟨hy, rfl⟩⟩

theorem return_iff_contact {A : Reading} {b s : ℝ} {x : ℂ} :
    Return A b s x ↔ 0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ Contact A b s x := by
  unfold Return Contact
  rw [mark_iff, mark_iff]
  constructor
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The four diagonal-segment contact types at parameter `t`,
exactly as in `C4Realization.separates_diagonal_contact`. -/
def SegmentContact (A : Reading) (b s t : ℝ) : Prop :=
  (∃ y ∈ Ioo b A.r, A.γ y = t * (1 + Complex.I) / 2 ∨
      A.γ y = t * A.R * (1 - Complex.I) / 2) ∨
  (∃ y ∈ Ioo A.c s, A.γ y = t * (-1 + Complex.I) / 2 ∨
      A.γ y = t * A.R * (1 + Complex.I) / 2)

/-- Any return point on the imaginary segment gives a diagonal
contact at its parameter.  This is the pointwise content of
`separates_diagonal_contact`, separated from the choice of
test path. -/
theorem segmentContact_of_return {A : Reading} {b s t : ℝ}
    (h : Return A b s ((t : ℂ) * Complex.I)) :
    SegmentContact A b s t := by
  obtain ⟨-, -, hmark⟩ := h
  have hswap : swap A.R ((t : ℂ) * Complex.I) = (t : ℂ) * A.R := by
    simp [swap, Complex.ext_iff]
    constructor <;> simp [mul_comm, mul_assoc]
  rcases hmark with hmark | hmark
  · obtain ⟨y, -, hy⟩ := hmark
    rcases hy with ⟨hyI, hxy⟩ | ⟨hyI, hxy⟩
    · left
      refine ⟨y, hyI, Or.inl ?_⟩
      simp only [Encounter.P] at hxy
      linear_combination (-(1 - Complex.I) / 2) * hxy +
        ((A.γ y - (t : ℂ)) / 2) * Complex.I_mul_I
    · right
      refine ⟨y, hyI, Or.inl ?_⟩
      simp only [Encounter.P, map_add, map_one, Complex.conj_I] at hxy
      linear_combination (-(1 + Complex.I) / 2) * hxy +
        ((A.γ y + (t : ℂ)) / 2) * Complex.I_mul_I
  · rw [hswap] at hmark
    obtain ⟨y, -, hy⟩ := hmark
    rcases hy with ⟨hyI, hxy⟩ | ⟨hyI, hxy⟩
    · left
      refine ⟨y, hyI, Or.inr ?_⟩
      simp only [Encounter.P] at hxy
      linear_combination (-(1 - Complex.I) / 2) * hxy +
        (A.γ y / 2) * Complex.I_mul_I
    · right
      refine ⟨y, hyI, Or.inr ?_⟩
      simp only [Encounter.P, map_add, map_one, Complex.conj_I] at hxy
      linear_combination (-(1 + Complex.I) / 2) * hxy +
        (A.γ y / 2) * Complex.I_mul_I

/-- The barrier is a compact connected continuum of contacts,
before any test path is chosen. -/
theorem separates_contact_continuum {A : Reading} {b s : ℝ}
    (h : Separates A b s) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧
      Blocks K (Metric.closedBall 0 1) 0 Complex.I ∧
      ∀ x ∈ K, 0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ Contact A b s x := by
  obtain ⟨K, hKc, hKconn, hRet, hBlocks⟩ := h
  exact ⟨K, hKc, hKconn, hBlocks,
    fun x hx => return_iff_contact.mp (hRet x hx)⟩

/-- Contacts occur at every radius in a nontrivial interval:
the norm image of the barrier contains `[m, M]` with `0 < m`,
and both extremal radii are attained. -/
theorem separates_norm_interval {A : Reading} {b s : ℝ}
    (h : Separates A b s) :
    ∃ K : Set ℂ, ∃ m M : ℝ, IsCompact K ∧ IsConnected K ∧
      Blocks K (Metric.closedBall 0 1) 0 Complex.I ∧
      (∀ x ∈ K, Return A b s x) ∧
      0 < m ∧ m ≤ M ∧ M ≤ 1 ∧
      Icc m M ⊆ (fun x => ‖x‖) '' K ∧
      (∃ x ∈ K, ‖x‖ = m) ∧ (∃ x ∈ K, ‖x‖ = M) := by
  obtain ⟨K, hKc, hKconn, hRet, hBlocks⟩ := h
  obtain ⟨u, huK⟩ := hBlocks (fun u : I => ((u : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by simp) (by simp)
    (fun u => by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg u.2.1]
      exact u.2.2)
  have hne : K.Nonempty := ⟨_, huK⟩
  obtain ⟨xmin, hxminK, hxmin⟩ :=
    hKc.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨xmax, hxmaxK, hxmax⟩ :=
    hKc.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨K, ‖xmin‖, ‖xmax‖, hKc, hKconn, hBlocks, hRet,
    (hRet xmin hxminK).1, hxmin hxmaxK, (hRet xmax hxmaxK).2.1,
    ?_, ⟨xmin, hxminK, rfl⟩, ⟨xmax, hxmaxK, rfl⟩⟩
  exact hKconn.isPreconnected.intermediate_value hxminK hxmaxK
    continuous_norm.continuousOn

/-- Every test path from `0` to `i` in the disk meets a
contact, of one of the four arc types. -/
theorem separates_path_contact {A : Reading} {b s : ℝ}
    (h : Separates A b s) (g : I → ℂ) (cg : Continuous g)
    (g0 : g 0 = 0) (g1 : g 1 = Complex.I)
    (gb : ∀ t, g t ∈ Metric.closedBall 0 1) :
    ∃ u : I, Return A b s (g u) ∧ Contact A b s (g u) := by
  obtain ⟨K, -, -, hRet, hBlocks⟩ := h
  obtain ⟨u, huK⟩ := hBlocks g cg g0 g1 gb
  exact ⟨u, hRet _ huK, (return_iff_contact.mp (hRet _ huK)).2.2⟩

/-- Segment contacts have extremal representatives: the
parameter set `{t ∈ [0,1] | t·i ∈ K}` is compact and nonempty,
its minimum and maximum are attained and positive, and each
extremal parameter gives a diagonal contact.  In particular
there is no escape `t → 0` for a fixed barrier. -/
theorem separates_segment_contact_extremal {A : Reading} {b s : ℝ}
    (h : Separates A b s) :
    ∃ K : Set ℂ, ∃ tmin tmax : ℝ, IsCompact K ∧ IsConnected K ∧
      Blocks K (Metric.closedBall 0 1) 0 Complex.I ∧
      (∀ x ∈ K, Return A b s x) ∧
      0 < tmin ∧ tmin ≤ tmax ∧ tmax ≤ 1 ∧
      SegmentContact A b s tmin ∧ SegmentContact A b s tmax ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * Complex.I ∈ K →
        tmin ≤ t ∧ t ≤ tmax := by
  obtain ⟨K, hKc, hKconn, hRet, hBlocks⟩ := h
  set T : Set ℝ := Icc 0 1 ∩ (fun t : ℝ => (t : ℂ) * Complex.I) ⁻¹' K
    with hT
  have hTcompact : IsCompact T :=
    isCompact_Icc.inter_right
      (hKc.isClosed.preimage (by fun_prop))
  obtain ⟨u, huK⟩ := hBlocks (fun u : I => ((u : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by simp) (by simp)
    (fun u => by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg u.2.1]
      exact u.2.2)
  have hTne : T.Nonempty := ⟨(u : ℝ), u.2, huK⟩
  obtain ⟨tmin, htminT, htmin⟩ :=
    hTcompact.exists_isMinOn hTne continuous_id.continuousOn
  obtain ⟨tmax, htmaxT, htmax⟩ :=
    hTcompact.exists_isMaxOn hTne continuous_id.continuousOn
  have htmin_pos : 0 < tmin := by
    have hnorm := (hRet _ htminT.2).1
    have : ‖(tmin : ℂ) * Complex.I‖ = tmin := by
      simp [abs_of_nonneg htminT.1.1]
    rwa [this] at hnorm
  exact ⟨K, tmin, tmax, hKc, hKconn, hBlocks, hRet, htmin_pos,
    htmin htmaxT, htmaxT.1.2,
    segmentContact_of_return (hRet _ htminT.2),
    segmentContact_of_return (hRet _ htmaxT.2),
    fun t ht htK => ⟨htmin ⟨ht, htK⟩, htmax ⟨ht, htK⟩⟩⟩

/-! ### Abstract `Blocks`-level countermodels for parity

A horizontal chord at height `c ∈ (0,1)` already blocks every
path from `0` to `i` in the closed unit disk, by the
intermediate value theorem on the imaginary part.  One chord
meets the imaginary segment once; two chords joined by a
vertical connector meet it exactly twice.  Hence segment
contact parity, and any continuum claim for the segment
contact set, cannot follow from `Blocks` + compact +
connected alone.  These models are not claimed to arise from
`Return`/`Mark` data. -/

/-- The full horizontal chord of the unit disk at height `c`. -/
def chord (c : ℝ) : Set ℂ :=
  {z | z.im = c ∧ |z.re| ≤ Real.sqrt (1 - c ^ 2)}

theorem chord_eq_image (c : ℝ) :
    chord c = (fun x : ℝ => (x : ℂ) + c * Complex.I) ''
      Icc (-Real.sqrt (1 - c ^ 2)) (Real.sqrt (1 - c ^ 2)) := by
  ext z
  constructor
  · rintro ⟨him, hre⟩
    refine ⟨z.re, abs_le.mp hre, ?_⟩
    apply Complex.ext <;> simp [him]
  · rintro ⟨x, hx, rfl⟩
    constructor
    · simp
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, sub_zero, add_zero]
      exact abs_le.mpr hx

theorem isCompact_chord (c : ℝ) : IsCompact (chord c) := by
  rw [chord_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem isConnected_chord (c : ℝ) : IsConnected (chord c) := by
  rw [chord_eq_image]
  exact (isConnected_Icc (by
    have := Real.sqrt_nonneg (1 - c ^ 2)
    linarith)).image _
    (by fun_prop : Continuous fun x : ℝ =>
      (x : ℂ) + c * Complex.I).continuousOn

theorem blocks_chord {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Blocks (chord c) (Metric.closedBall 0 1) 0 Complex.I := by
  intro g cg g0 g1 gb
  have hmem : c ∈ Icc ((g 0).im) ((g 1).im) := by
    simp [g0, g1, hc0.le, hc1.le]
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
    ((Complex.continuous_im.comp cg).continuousOn) hmem
  simp only [Function.comp_apply] at hu
  refine ⟨u, hu, ?_⟩
  have hnorm : ‖g u‖ ≤ 1 := by
    have := gb u
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  apply Real.abs_le_sqrt
  have hsq : (g u).re ^ 2 + (g u).im ^ 2 ≤ 1 := by
    have h := Complex.normSq_eq_norm_sq (g u)
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg (g u)]
  rw [hu] at hsq
  linarith

theorem chord_segment_contacts (c : ℝ) :
    {t : ℝ | (t : ℂ) * Complex.I ∈ chord c} = {c} := by
  ext t
  simp [chord, Real.sqrt_nonneg]

/-- The vertical connector at `re = 7/10` joining the chords. -/
def vert : Set ℂ :=
  {z | z.re = 7 / 10 ∧ z.im ∈ Icc (1 / 3 : ℝ) (2 / 3)}

/-- Two chords joined by a vertical connector at `re = 7/10`. -/
def twoChord : Set ℂ :=
  chord (1 / 3) ∪ chord (2 / 3) ∪ vert

theorem vert_eq_image :
    vert = (fun y : ℝ => (7 / 10 : ℂ) + (y : ℂ) * Complex.I) ''
      Icc (1 / 3) (2 / 3) := by
  ext z
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨z.im, him, ?_⟩
    apply Complex.ext <;> simp [hre]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by simp, ?_⟩
    simpa using hy

theorem isCompact_vert : IsCompact vert := by
  rw [vert_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem isConnected_vert : IsConnected vert := by
  rw [vert_eq_image]
  exact (isConnected_Icc (by norm_num)).image _
    (by fun_prop : Continuous fun y : ℝ =>
      (7 / 10 : ℂ) + (y : ℂ) * Complex.I).continuousOn

theorem mem_vert {y : ℝ} (hy : y ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    (7 / 10 : ℂ) + (y : ℂ) * Complex.I ∈ vert :=
  ⟨by simp, by simpa using hy⟩

theorem mem_chord_connector {c : ℝ}
    (h : (7 : ℝ) / 10 ≤ Real.sqrt (1 - c ^ 2)) :
    (7 / 10 : ℂ) + (c : ℂ) * Complex.I ∈ chord c := by
  refine ⟨by simp, ?_⟩
  have hre : ((7 / 10 : ℂ) + (c : ℂ) * Complex.I).re = 7 / 10 := by simp
  rw [hre, abs_of_nonneg (by norm_num)]
  exact h

theorem isCompact_twoChord : IsCompact twoChord :=
  ((isCompact_chord _).union (isCompact_chord _)).union isCompact_vert

theorem isConnected_twoChord : IsConnected twoChord := by
  have h13 : (7 : ℝ) / 10 ≤ Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h23 : (7 : ℝ) / 10 ≤ Real.sqrt (1 - (2 / 3 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have step1 : IsConnected (chord (1 / 3) ∪ vert) :=
    IsConnected.union
      ⟨(7 / 10 : ℂ) + ((1 / 3 : ℝ) : ℂ) * Complex.I,
        mem_chord_connector h13, mem_vert (by norm_num)⟩
      (isConnected_chord _) isConnected_vert
  have step2 : IsConnected ((chord (1 / 3) ∪ vert) ∪ chord (2 / 3)) :=
    IsConnected.union
      ⟨(7 / 10 : ℂ) + ((2 / 3 : ℝ) : ℂ) * Complex.I,
        Or.inr (mem_vert (by norm_num)), mem_chord_connector h23⟩
      step1 (isConnected_chord _)
  rwa [twoChord, union_right_comm]

theorem blocks_twoChord :
    Blocks twoChord (Metric.closedBall 0 1) 0 Complex.I := by
  intro g cg g0 g1 gb
  obtain ⟨u, hu⟩ := blocks_chord (c := 1 / 3) (by norm_num) (by norm_num)
    g cg g0 g1 gb
  exact ⟨u, Or.inl (Or.inl hu)⟩

theorem twoChord_segment_contacts :
    {t : ℝ | (t : ℂ) * Complex.I ∈ twoChord} = {1 / 3, 2 / 3} := by
  ext t
  simp only [twoChord, vert, mem_union, mem_setOf_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ((⟨h1, -⟩ | ⟨h1, -⟩) | ⟨h1, -⟩)
    · left
      have : ((t : ℂ) * Complex.I).im = t := by simp
      rw [this] at h1
      exact h1
    · right
      have : ((t : ℂ) * Complex.I).im = t := by simp
      rw [this] at h1
      exact h1
    · have : ((t : ℂ) * Complex.I).re = 0 := by simp
      rw [this] at h1
      norm_num at h1
  · rintro (rfl | rfl)
    · left; left
      constructor <;> simp [Real.sqrt_nonneg]
    · left; right
      constructor <;> simp [Real.sqrt_nonneg]

/-- Segment-contact parity is not forced by barrier topology:
compact connected blockers of `0 → i` in the disk can meet the
imaginary segment once or exactly twice.  Abstract
`Blocks`-level models only; `Return`/`Mark` structure is not
used and would be needed for any parity upgrade. -/
theorem blocks_contact_parity_not_forced :
    ∃ K₁ K₂ : Set ℂ,
      IsCompact K₁ ∧ IsConnected K₁ ∧
        Blocks K₁ (Metric.closedBall 0 1) 0 Complex.I ∧
        {t : ℝ | (t : ℂ) * Complex.I ∈ K₁} = {1 / 3} ∧
      IsCompact K₂ ∧ IsConnected K₂ ∧
        Blocks K₂ (Metric.closedBall 0 1) 0 Complex.I ∧
        {t : ℝ | (t : ℂ) * Complex.I ∈ K₂} = {1 / 3, 2 / 3} :=
  ⟨chord (1 / 3), twoChord, isCompact_chord _, isConnected_chord _,
    blocks_chord (by norm_num) (by norm_num), chord_segment_contacts _,
    isCompact_twoChord, isConnected_twoChord, blocks_twoChord,
    twoChord_segment_contacts⟩

/-! ### Label cover and selector-state dichotomy

Under `UnitPair` endpoint values, the four arc images have
endpoints of norm `√2 > 1`, so on the barrier `K` (norm `≤ 1`)
the closed-arc label sets are exactly the four contact types,
are compact, and cover `K`.  Under `NoExtra` the two direct
labels are disjoint and the two swap labels are disjoint:
a direct--direct interface would be a quarter-turn pair
`γ y' = i·γ y`, exactly what `NoExtra` forbids.  Connectedness
then gives the dichotomy: either `K` carries a single label
(constant selector state), or there is a direct--swap
interface, which unwinds to a reflection relation between
curve points.  The parent-producing interfaces are precisely
the ones `NoExtra` kills. -/

/-- Left testing arc image, closed parameter interval. -/
def arcA (A : Reading) (b : ℝ) : Set ℂ :=
  (fun y => P * A.γ y) '' Icc b A.r

/-- Right testing arc image, closed parameter interval. -/
def arcB (A : Reading) (s : ℝ) : Set ℂ :=
  (fun y => conj P * A.γ y) '' Icc A.c s

theorem isCompact_arcA (A : Reading) (b : ℝ) :
    IsCompact (arcA A b) :=
  isCompact_Icc.image (continuous_const.mul A.cg)

theorem isCompact_arcB (A : Reading) (s : ℝ) :
    IsCompact (arcB A s) :=
  isCompact_Icc.image (continuous_const.mul A.cg)

theorem isCompact_swap_preimage_arcA (A : Reading) (b : ℝ) :
    IsCompact (swap A.R ⁻¹' arcA A b) := by
  have h : swap A.R ⁻¹' arcA A b = swap A.R '' arcA A b := by
    ext x
    constructor
    · intro hx
      exact ⟨swap A.R x, hx, swap_twice A.unit x⟩
    · rintro ⟨y, hy, rfl⟩
      show swap A.R (swap A.R y) ∈ arcA A b
      rwa [swap_twice A.unit]
  rw [h]
  exact (isCompact_arcA A b).image (swap_cont A.R)

theorem isCompact_swap_preimage_arcB (A : Reading) (s : ℝ) :
    IsCompact (swap A.R ⁻¹' arcB A s) := by
  have h : swap A.R ⁻¹' arcB A s = swap A.R '' arcB A s := by
    ext x
    constructor
    · intro hx
      exact ⟨swap A.R x, hx, swap_twice A.unit x⟩
    · rintro ⟨y, hy, rfl⟩
      show swap A.R (swap A.R y) ∈ arcB A s
      rwa [swap_twice A.unit]
  rw [h]
  exact (isCompact_arcB A s).image (swap_cont A.R)

private theorem sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg 2]

/-- Endpoint exclusion on the left arc: a point of norm `≤ 1`
of the form `P·γ y`, `y ∈ Icc b r`, has `y` in the open arc,
since both endpoint values have norm `√2`. -/
theorem mem_Ioo_of_mem_arcA {A : Reading} {k : Sectors A.γ}
    {T : Set Triple} {b s d : ℝ} (u : UnitPair A k b s d T)
    {z : ℂ} {y : ℝ} (hz : ‖z‖ ≤ 1) (hy : y ∈ Icc b A.r)
    (h : z = P * A.γ y) : y ∈ Ioo b A.r := by
  refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
  · intro hyeq
    rw [← hyeq, u.one, mul_one] at h
    rw [h, P_norm] at hz
    exact not_le.mpr sqrt_two_gt_one hz
  · intro hyeq
    rw [hyeq, A.data.atR] at h
    rw [h, norm_mul, P_norm, A.unit, mul_one] at hz
    exact not_le.mpr sqrt_two_gt_one hz

/-- Endpoint exclusion on the right arc. -/
theorem mem_Ioo_of_mem_arcB {A : Reading} {k : Sectors A.γ}
    {T : Set Triple} {b s d : ℝ} (u : UnitPair A k b s d T)
    {z : ℂ} {y : ℝ} (hz : ‖z‖ ≤ 1) (hy : y ∈ Icc A.c s)
    (h : z = conj P * A.γ y) : y ∈ Ioo A.c s := by
  have hP : conj P * Complex.I = P := by
    apply Complex.ext <;> simp [P]
  have hPR : conj P * (Complex.I * A.R) = P * A.R := by
    apply Complex.ext <;> simp [P] <;> ring
  refine ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩
  · intro hyeq
    rw [← hyeq, A.data.atC, hP] at h
    rw [h, P_norm] at hz
    exact not_le.mpr sqrt_two_gt_one hz
  · intro hyeq
    rw [hyeq, u.last_mark, hPR] at h
    rw [h, norm_mul, P_norm, A.unit, mul_one] at hz
    exact not_le.mpr sqrt_two_gt_one hz

/-- The two direct labels are disjoint under `NoExtra`: a
common point would give `γ y' = i·γ y` across the testing
arcs, a quarter-turn contact `NoExtra` forbids.  The same
argument applied to `swap x` gives disjointness of the swap
labels. -/
theorem not_mem_arcA_and_arcB {A : Reading} {k : Sectors A.γ}
    {T : Set Triple} {b s d : ℝ} (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ¬ (z ∈ arcA A b ∧ z ∈ arcB A s) := by
  rintro ⟨⟨y, hy, rfl⟩, ⟨y', hy', h⟩⟩
  have hyo : y ∈ Ioo b A.r :=
    mem_Ioo_of_mem_arcA u hz hy rfl
  have hy'o : y' ∈ Ioo A.c s :=
    mem_Ioo_of_mem_arcB u hz hy' h.symm
  apply n.1 y hyo
  refine ⟨y', ?_⟩
  simp only [Encounter.P, map_add, map_one, Complex.conj_I] at h
  linear_combination ((1 + Complex.I) / 2) * h +
    ((A.γ y' + A.γ y) / 2) * Complex.I_mul_I

/-- Connectedness against a closed two-set cover with disjoint
traces: the connected set lies in one side. -/
theorem subset_of_connected_cover_disjoint {K U V : Set ℂ}
    (hK : IsConnected K) (hcover : K ⊆ U ∪ V)
    (hU : IsClosed U) (hV : IsClosed V)
    (hdisj : Disjoint (K ∩ U) (K ∩ V)) : K ⊆ U ∨ K ⊆ V := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x, hxK, hxU⟩ := not_subset.mp hcon.1
  obtain ⟨y, hyK, hyV⟩ := not_subset.mp hcon.2
  have hxV : x ∈ V := (hcover hxK).resolve_left hxU
  have hyU : y ∈ U := (hcover hyK).resolve_right hyV
  have hsub : K ⊆ Uᶜ ∪ Vᶜ := by
    intro z hzK
    by_contra hz
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hz
    exact Set.disjoint_left.mp hdisj ⟨hzK, hz.1⟩ ⟨hzK, hz.2⟩
  obtain ⟨z, hzK, hzU, hzV⟩ := hK.isPreconnected Uᶜ Vᶜ
    hU.isOpen_compl hV.isOpen_compl hsub ⟨x, hxK, hxU⟩ ⟨y, hyK, hyV⟩
  rcases hcover hzK with h | h
  · exact hzU h
  · exact hzV h

theorem swap_P_mul (R z : ℂ) :
    swap R (P * z) = P * R * conj z := by
  apply Complex.ext <;> simp [swap, P] <;> ring

theorem swap_conjP_mul (R z : ℂ) :
    swap R (conj P * z) = Complex.I * P * R * conj z := by
  apply Complex.ext <;> simp [swap, P] <;> ring

/-- Selector-state dichotomy for the barrier: under `UnitPair`
and `NoExtra`, either the barrier carries a single contact
label, or there is a direct--swap interface unwinding to a
reflection relation between curve points in the testing arcs.
The quarter-turn (parent-producing) interfaces are exactly
the ones `NoExtra` excludes. -/
theorem separates_label_dichotomy {A : Reading} {k : Sectors A.γ}
    {T : Set Triple} {b s d : ℝ} (u : UnitPair A k b s d T)
    (h : Separates A b s) (n : NoExtra A b s) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧
      Blocks K (Metric.closedBall 0 1) 0 Complex.I ∧
      (∀ x ∈ K, Return A b s x) ∧
      IsCompact (K ∩ arcA A b) ∧ IsCompact (K ∩ arcB A s) ∧
      IsCompact (K ∩ swap A.R ⁻¹' arcA A b) ∧
      IsCompact (K ∩ swap A.R ⁻¹' arcB A s) ∧
      K = (K ∩ arcA A b) ∪ (K ∩ arcB A s) ∪
        (K ∩ swap A.R ⁻¹' arcA A b) ∪ (K ∩ swap A.R ⁻¹' arcB A s) ∧
      Disjoint (K ∩ arcA A b) (K ∩ arcB A s) ∧
      Disjoint (K ∩ swap A.R ⁻¹' arcA A b)
        (K ∩ swap A.R ⁻¹' arcB A s) ∧
      ((K = K ∩ arcA A b) ∨ (K = K ∩ arcB A s) ∨
        (K = K ∩ swap A.R ⁻¹' arcA A b) ∨
        (K = K ∩ swap A.R ⁻¹' arcB A s) ∨
        (∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo b A.r,
          A.γ y' = A.R * conj (A.γ y)) ∨
        (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo A.c s,
          A.γ y' = -A.R * conj (A.γ y)) ∨
        (∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo A.c s,
          A.γ y' = Complex.I * A.R * conj (A.γ y)) ∨
        (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo b A.r,
          A.γ y' = Complex.I * A.R * conj (A.γ y))) := by
  obtain ⟨K, hKc, hKconn, hRet, hBlocks⟩ := h
  -- The four label sets cover `K`.
  have hcover : K ⊆ (K ∩ arcA A b) ∪ (K ∩ arcB A s) ∪
      (K ∩ swap A.R ⁻¹' arcA A b) ∪ (K ∩ swap A.R ⁻¹' arcB A s) := by
    intro x hxK
    rcases (return_iff_contact.mp (hRet x hxK)).2.2 with
      ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
    · exact Or.inl (Or.inl (Or.inl
        ⟨hxK, y, ⟨hy.1.le, hy.2.le⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr
        ⟨hxK, y, ⟨hy.1.le, hy.2.le⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨hxK, y, ⟨hy.1.le, hy.2.le⟩, hxy.symm⟩)
    · exact Or.inr ⟨hxK, y, ⟨hy.1.le, hy.2.le⟩, hxy.symm⟩
  have hKeq : K = (K ∩ arcA A b) ∪ (K ∩ arcB A s) ∪
      (K ∩ swap A.R ⁻¹' arcA A b) ∪ (K ∩ swap A.R ⁻¹' arcB A s) :=
    subset_antisymm hcover (by
      intro x hx
      rcases hx with ((⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩) | ⟨hx, -⟩ <;> exact hx)
  have hdisjAB : Disjoint (K ∩ arcA A b) (K ∩ arcB A s) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨hxK, hxA⟩ ⟨-, hxB⟩
    exact not_mem_arcA_and_arcB u n (hRet x hxK).2.1 ⟨hxA, hxB⟩
  have hdisjCD : Disjoint (K ∩ swap A.R ⁻¹' arcA A b)
      (K ∩ swap A.R ⁻¹' arcB A s) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨hxK, hxA⟩ ⟨-, hxB⟩
    apply not_mem_arcA_and_arcB u n (z := swap A.R x) _ ⟨hxA, hxB⟩
    rw [swap_norm A.unit]
    exact (hRet x hxK).2.1
  refine ⟨K, hKc, hKconn, hBlocks, hRet,
    hKc.inter_right (isCompact_arcA A b).isClosed,
    hKc.inter_right (isCompact_arcB A s).isClosed,
    hKc.inter_right (isCompact_swap_preimage_arcA A b).isClosed,
    hKc.inter_right (isCompact_swap_preimage_arcB A s).isClosed,
    hKeq, hdisjAB, hdisjCD, ?_⟩
  -- Direct and swap label unions.
  set D : Set ℂ := (K ∩ arcA A b) ∪ (K ∩ arcB A s) with hD
  set S : Set ℂ := (K ∩ swap A.R ⁻¹' arcA A b) ∪
    (K ∩ swap A.R ⁻¹' arcB A s) with hS
  have hDclosed : IsClosed D :=
    ((hKc.inter_right (isCompact_arcA A b).isClosed).union
      (hKc.inter_right (isCompact_arcB A s).isClosed)).isClosed
  have hSclosed : IsClosed S :=
    ((hKc.inter_right (isCompact_swap_preimage_arcA A b).isClosed).union
      (hKc.inter_right (isCompact_swap_preimage_arcB A s).isClosed)).isClosed
  have hDK : D ⊆ K := by
    rintro x (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hSK : S ⊆ K := by
    rintro x (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  by_cases hinter : ∃ x ∈ K, x ∈ D ∧ x ∈ S
  · -- Interface: unwind to a reflection relation.
    obtain ⟨x, hxK, hxD, hxS⟩ := hinter
    have hxnorm : ‖x‖ ≤ 1 := (hRet x hxK).2.1
    have hswapnorm : ‖swap A.R x‖ ≤ 1 := by
      rw [swap_norm A.unit]; exact hxnorm
    rcases hxD with ⟨-, ⟨y, hy, hxy⟩⟩ | ⟨-, ⟨y, hy, hxy⟩⟩ <;>
      rcases hxS with ⟨-, ⟨y', hy', hxy'⟩⟩ | ⟨-, ⟨y', hy', hxy'⟩⟩
    all_goals dsimp only at hxy hxy'
    · -- A ∩ C
      have hyo := mem_Ioo_of_mem_arcA u hxnorm hy hxy.symm
      have hy'o := mem_Ioo_of_mem_arcA u hswapnorm hy' hxy'.symm
      right; right; right; right; left
      refine ⟨y, hyo, y', hy'o, ?_⟩
      have h1 : P * A.γ y' = P * A.R * conj (A.γ y) := by
        rw [hxy', ← hxy, swap_P_mul]
      have hP : P ≠ 0 := by simp [P, Complex.ext_iff]
      exact mul_left_cancel₀ hP (b := A.γ y')
        (c := A.R * conj (A.γ y)) (by linear_combination h1)
    · -- A ∩ D
      have hyo := mem_Ioo_of_mem_arcA u hxnorm hy hxy.symm
      have hy'o := mem_Ioo_of_mem_arcB u hswapnorm hy' hxy'.symm
      right; right; right; right; right; right; left
      refine ⟨y, hyo, y', hy'o, ?_⟩
      have h1 : conj P * A.γ y' = P * A.R * conj (A.γ y) := by
        rw [hxy', ← hxy, swap_P_mul]
      simp only [Encounter.P, map_add, map_one, Complex.conj_I] at h1
      linear_combination ((1 + Complex.I) / 2) * h1 +
        ((A.γ y' + A.R * conj (A.γ y)) / 2) * Complex.I_mul_I
    · -- B ∩ C
      have hyo := mem_Ioo_of_mem_arcB u hxnorm hy hxy.symm
      have hy'o := mem_Ioo_of_mem_arcA u hswapnorm hy' hxy'.symm
      right; right; right; right; right; right; right
      refine ⟨y, hyo, y', hy'o, ?_⟩
      have h1 : P * A.γ y' = Complex.I * P * A.R * conj (A.γ y) := by
        rw [hxy', ← hxy, swap_conjP_mul]
      have hP : P ≠ 0 := by simp [P, Complex.ext_iff]
      exact mul_left_cancel₀ hP (b := A.γ y')
        (c := Complex.I * A.R * conj (A.γ y)) (by linear_combination h1)
    · -- B ∩ D
      have hyo := mem_Ioo_of_mem_arcB u hxnorm hy hxy.symm
      have hy'o := mem_Ioo_of_mem_arcB u hswapnorm hy' hxy'.symm
      right; right; right; right; right; left
      refine ⟨y, hyo, y', hy'o, ?_⟩
      have h1 : conj P * A.γ y' =
          Complex.I * P * A.R * conj (A.γ y) := by
        rw [hxy', ← hxy, swap_conjP_mul]
      simp only [Encounter.P, map_add, map_one, Complex.conj_I] at h1
      linear_combination ((1 + Complex.I) / 2) * h1 +
        (A.γ y' / 2 + A.R * conj (A.γ y) +
          Complex.I * A.R * conj (A.γ y) / 2) * Complex.I_mul_I
  · -- No interface: `K` lies in one side, then in one label.
    push_neg at hinter
    have hdisjDS : Disjoint (K ∩ D) (K ∩ S) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨hxK, hxD⟩ ⟨-, hxS⟩
      exact hinter x hxK hxD hxS
    have hcoverDS : K ⊆ D ∪ S := by
      intro x hxK
      rcases hcover hxK with ((h1 | h1) | h1) | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    rcases subset_of_connected_cover_disjoint hKconn hcoverDS
        hDclosed hSclosed hdisjDS with hKD | hKS
    · have hKeqD : K = D := subset_antisymm hKD hDK
      rcases subset_of_connected_cover_disjoint hKconn
          (fun x hxK => by
            have := hKeqD ▸ hxK
            exact this)
          (hKc.inter_right (isCompact_arcA A b).isClosed).isClosed
          (hKc.inter_right (isCompact_arcB A s).isClosed).isClosed
          (by
            apply Set.disjoint_left.mpr
            rintro x ⟨-, hxA⟩ ⟨-, hxB⟩
            exact Set.disjoint_left.mp hdisjAB hxA hxB)
          with h1 | h1
      · left
        exact subset_antisymm h1 inter_subset_left
      · right; left
        exact subset_antisymm h1 inter_subset_left
    · have hKeqS : K = S := subset_antisymm hKS hSK
      rcases subset_of_connected_cover_disjoint hKconn
          (fun x hxK => by
            have := hKeqS ▸ hxK
            exact this)
          (hKc.inter_right
            (isCompact_swap_preimage_arcA A b).isClosed).isClosed
          (hKc.inter_right
            (isCompact_swap_preimage_arcB A s).isClosed).isClosed
          (by
            apply Set.disjoint_left.mpr
            rintro x ⟨-, hxA⟩ ⟨-, hxB⟩
            exact Set.disjoint_left.mp hdisjCD hxA hxB)
          with h1 | h1
      · right; right; left
        exact subset_antisymm h1 inter_subset_left
      · right; right; right; left
        exact subset_antisymm h1 inter_subset_left


/-! ### Bearing dichotomy

Either the barrier attains unit norm, or it has returns in
every direction.  This is a continuum statement, not a winding
number: chord and circle blockers show no degree is forced.
The proof is the ray--arc--segment test path at a radius
strictly above the barrier's maximum norm. -/

theorem separates_bearing_surjective_or_unit {A : Reading}
    {b s : ℝ} (h : Separates A b s) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧
      Blocks K (Metric.closedBall 0 1) 0 Complex.I ∧
      (∀ x ∈ K, Return A b s x) ∧
      ((∃ x ∈ K, ‖x‖ = 1) ∨
        ∀ w : Circle, ∃ x ∈ K, bearing x = w) := by
  obtain ⟨K, hKc, hKconn, hRet, hBlocks⟩ := h
  refine ⟨K, hKc, hKconn, hBlocks, hRet, ?_⟩
  by_cases hunit : ∃ x ∈ K, ‖x‖ = 1
  · exact Or.inl hunit
  right
  push_neg at hunit
  obtain ⟨u, huK⟩ := hBlocks (fun u : I => ((u : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by simp) (by simp)
    (fun u => by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg u.2.1]
      exact u.2.2)
  obtain ⟨xmax, hxmaxK, hxmax⟩ :=
    hKc.exists_isMaxOn ⟨_, huK⟩ continuous_norm.continuousOn
  set M : ℝ := ‖xmax‖ with hM
  have hMpos : 0 < M := (hRet xmax hxmaxK).1
  have hMlt : M < 1 :=
    lt_of_le_of_ne (hRet xmax hxmaxK).2.1 (hunit xmax hxmaxK)
  set ρ : ℝ := (M + 1) / 2 with hρ
  have hρM : M < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρpos : 0 < ρ := by linarith
  intro w
  by_contra hw
  push_neg at hw
  -- Ray, arc, segment test path at radius `ρ`.
  let p1 : Path 0 ((ρ : ℂ) * (w : ℂ)) :=
    Path.segment 0 ((ρ : ℂ) * (w : ℂ))
  let p2 : Path ((ρ : ℂ) * (w : ℂ)) ((ρ : ℂ) * Complex.I) :=
    ⟨⟨fun t : I => (ρ : ℂ) *
      (Circle.exp ((1 - (t : ℝ)) * Complex.arg (w : ℂ) +
        (t : ℝ) * (Real.pi / 2)) : ℂ), by
      apply continuous_const.mul
      apply continuous_subtype_val.comp
      apply Circle.exp.continuous.comp
      fun_prop⟩, by
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      congr 1
      simp [bearing], by
      simp only [sub_self, zero_mul, one_mul, zero_add]
      congr 1
      simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]⟩
  let p3 : Path ((ρ : ℂ) * Complex.I) Complex.I :=
    Path.segment ((ρ : ℂ) * Complex.I) Complex.I
  let g : Path 0 Complex.I := (p1.trans p2).trans p3
  have hnorm_le : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx => hxmax hx
  obtain ⟨t, htK⟩ := hBlocks (fun t => g t) g.continuous
    g.source g.target (fun t => by
      have htmem : g t ∈ range g := ⟨t, rfl⟩
      rw [show g = (p1.trans p2).trans p3 from rfl,
        Path.trans_range, Path.trans_range] at htmem
      simp only [mem_union] at htmem
      rw [Metric.mem_closedBall, dist_zero_right]
      show ‖g t‖ ≤ 1
      rcases htmem with (⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩
      · -- segment `0 → ρw`
        rw [← ha]
        simp only [p1, Path.segment_apply,
          AffineMap.lineMap_apply_module, Complex.real_smul, mul_zero,
          zero_add]
        rw [norm_mul, norm_mul]
        have ha : (a : ℝ) ≤ 1 := a.2.2
        have hw1 : ‖(w : ℂ)‖ = 1 := by simp
        rw [hw1, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg a.2.1, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hρpos]
        nlinarith [a.2.1]
      · -- arc at radius `ρ`
        rw [← ha]
        show ‖(ρ : ℂ) * (Circle.exp ((1 - (a : ℝ)) *
          Complex.arg (w : ℂ) + (a : ℝ) * (Real.pi / 2)) : ℂ)‖ ≤ 1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hρpos]
        have : ‖(Circle.exp ((1 - (a : ℝ)) * Complex.arg (w : ℂ) +
            (a : ℝ) * (Real.pi / 2)) : ℂ)‖ = 1 :=
          (Circle.exp _).norm_coe
        rw [this, mul_one]
        exact hρ1.le
      · -- segment `ρi → i`
        rw [← ha]
        simp only [p3, Path.segment_apply,
          AffineMap.lineMap_apply_module, Complex.real_smul]
        have hcoeff : ((1 - (a : ℝ) : ℝ) : ℂ) * ((ρ : ℂ) * Complex.I) +
            (a : ℝ) * Complex.I =
            (((1 - (a : ℝ)) * ρ + (a : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hcoeff, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by nlinarith [a.2.1, a.2.2, hρpos.le, hρ1.le] :
            (0 : ℝ) ≤ (1 - (a : ℝ)) * ρ + (a : ℝ))]
        nlinarith [a.2.1, a.2.2, hρpos, hρ1.le])
  have htmem : g t ∈ range g := ⟨t, rfl⟩
  rw [show g = (p1.trans p2).trans p3 from rfl,
        Path.trans_range, Path.trans_range] at htmem
  simp only [mem_union] at htmem
  rcases htmem with (⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩
  · -- Ray point in `K` has bearing `w`, contradiction.
    apply hw _ htK
    have hz0 : g t ≠ 0 := norm_pos_iff.mp (hRet _ htK).1
    have hform : g t = ((a : ℝ) * ρ : ℂ) * (w : ℂ) := by
      rw [← ha]
      simp only [p1, Path.segment_apply,
        AffineMap.lineMap_apply_module, Complex.real_smul, mul_zero,
        zero_add]
      ring
    have haρ : 0 < (a : ℝ) * ρ :=
      lt_of_le_of_ne (mul_nonneg a.2.1 hρpos.le)
        (fun h => hz0 (by
          rw [hform]
          have h0 : ((a : ℝ) : ℂ) * (ρ : ℂ) = 0 := by
            have h1 : (((a : ℝ) * ρ : ℝ) : ℂ) = 0 := by
              exact_mod_cast h.symm
            push_cast at h1
            exact h1
          rw [h0]
          simp))
    apply Subtype.ext
    have hw1 : ‖(w : ℂ)‖ = 1 := by simp
    have hden : ‖((a : ℝ) : ℂ) * (ρ : ℂ) * (w : ℂ)‖ = (a : ℝ) * ρ := by
      rw [norm_mul, norm_mul, hw1, mul_one]
      simp [abs_of_nonneg a.2.1, abs_of_pos hρpos]
    rw [C4Realization.coe_bearing hz0, hform, hden,
      show ((a : ℝ) : ℂ) * (ρ : ℂ) * (w : ℂ) =
        (((a : ℝ) * ρ : ℝ) : ℂ) * (w : ℂ) by push_cast; ring]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast haρ.ne')
  · -- Arc point has norm `ρ > M`, contradiction.
    have hnorm : ‖g t‖ = ρ := by
      rw [← ha]
      show ‖(ρ : ℂ) * (Circle.exp ((1 - (a : ℝ)) *
        Complex.arg (w : ℂ) + (a : ℝ) * (Real.pi / 2)) : ℂ)‖ = ρ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρpos]
      have : ‖(Circle.exp ((1 - (a : ℝ)) * Complex.arg (w : ℂ) +
          (a : ℝ) * (Real.pi / 2)) : ℂ)‖ = 1 :=
        (Circle.exp _).norm_coe
      rw [this, mul_one]
    have := hnorm_le _ htK
    rw [hnorm] at this
    linarith
  · -- Segment point has norm `≥ ρ > M`, contradiction.
    have hnorm : ρ ≤ ‖g t‖ := by
      rw [← ha]
      simp only [p3, Path.segment_apply,
        AffineMap.lineMap_apply_module, Complex.real_smul]
      have hcoeff : ((1 - (a : ℝ) : ℝ) : ℂ) * ((ρ : ℂ) * Complex.I) +
          (a : ℝ) * Complex.I =
          (((1 - (a : ℝ)) * ρ + (a : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hcoeff, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith [a.2.1, a.2.2, hρpos.le, hρ1.le] :
          (0 : ℝ) ≤ (1 - (a : ℝ)) * ρ + (a : ℝ))]
      nlinarith [a.2.1, a.2.2, hρpos, hρ1.le]
    have := hnorm_le _ htK
    linarith


end SquarePeg.DiagonalContact
end
