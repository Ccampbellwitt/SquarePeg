import SquarePeg.CoherenceExclusion

/-!
# Does `Reading.gap` plus `NoExtra` force a half-subfamily?

Twenty-seventh pass (December 24).  Pass 26 isolated
`Reading.gap` as the one identified input with discriminating
power: the pass-23 incoherent polygon fails exactly there,
so either `gap + NoExtra` forces `HalfSubfamily` by a winding
argument coupling the phase lift `φ` to pivot separation
(square exclusion possibly unnecessary), or a repaired polygon
crossing segment `P--P*R` on the `r--c` arc gives a genuine
incoherent package and exclusion must enter essentially.

Pass criteria, stated in advance.  Close: `Reading.gap` plus
`NoExtra` plus the package implies `HalfSubfamily`, by a
winding coupling of phase to pivot separation.  Kill:
`gap + NoExtra` is compatible with `¬ HalfSubfamily`, by a
repaired polygon/model crossing `P--P*R` with incoherence
preserved and verified exactly, or by a proof that the gap
data is independent of pivot separation.  Conditional: the
exact extra hypothesis named and shown sufficient.

First, a framing correction that the pass depends on:
`Reading.gap` is not an extra hypothesis on top of the
package.  `UnitPair A k b s d T` takes `A : Reading`, whose
`gap` field is `φ r ≠ φ c`; every theorem assuming `UnitPair`
-- including the pass-26 trichotomy -- already assumes the
gap.  What the pass-23 polygon lacks is not an abstract
hypothesis but realizability: no `Reading` exists for that
curve at all (pass 25).  So the question is whether the
genuine `γ`-linkage of `φ` (a lift of the argument of
`cross P (P*R) (γ t)`) to the parent locus forces coherence,
where the abstract protected-incoherent model of pass 26,
which has no `γ` and no `φ`, cannot decide it.

What is proved here.  The geometric content of the gap is
exactly segment contact on both arcs
(`segment_contacts_of_reading`): the curve meets the open
segment `P--P*R` at a parameter in `(r, c)` and at a
parameter in `(c, r+1)`.  This is the winding statement in
usable form: `φ r - φ c` is a nonzero integer
(`Reading.turn`), the endpoint phases are not half-integers
(a half-integer phase at `c` would put `i` on the segment,
forcing `R = i`, contradicting period injectivity), so a
half-integer level lies strictly between the endpoint phases
and `strict_hit` produces the contacts.  The trichotomy is
then restated with the contacts packaged into the protected
incoherent branch
(`halfSubfamily_or_square_or_protected_incoherent_with_contacts`):
that branch, if realizable at all, is realizable only by a
curve crossing `P--P*R` on both arcs, which is precisely
what the pass-23 polygon does not do and what a repaired
design must.  Finally, `φ` as an abstract function carries
no force (`abstract_phi_turn_incoherent`): the folded arc
admits a continuous phase with integer turn at the marks,
periodic on the traversal interval, while remaining
sign-incoherent with height/leg floors.  Any winding proof
must therefore use the linkage of `φ` to `γ` through the
segment contacts and prediction interiority, not the phase
function alone.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.GapWinding
open Set Filter Topology SidePasting Transport Mirror Nested
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- A half-integer phase at `c` is impossible: it would put
`γ c = i` on the open segment `P--P*R`, and solving
`i = (1+i)(1 + t(R-1))` with `‖R‖ = 1` forces `t = 1/2` and
`R = i`, contradicting period injectivity at the marks
`r < c < r+1`. -/
theorem phi_c_not_half_integer (A : Reading) :
    ∀ n : ℤ, A.φ A.c ≠ 1 / 2 + n := by
  intro n hn
  have hspin := (A.data.valid A.c).2.2
  rw [hn] at hspin
  have hinside : Inside P (P * A.R) (A.γ A.c) :=
    inside_of_half (A.data.valid A.c).1 (A.data.valid A.c).2.1
      hspin
  obtain ⟨t, ht, hseg⟩ := hinside
  rw [A.data.atC] at hseg
  -- Imaginary part: `1 = 1 + t (R.re + R.im - 1)`, so
  -- `R.re + R.im = 1`; with `‖R‖ = 1` this forces
  -- `R = 1` or `R = i` (`unit_end`), both excluded.
  have him := congrArg Complex.im hseg
  simp only [P, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    add_zero, zero_add, mul_zero, mul_one, one_mul, sub_zero]
    at him
  have hsum : A.R.re + A.R.im = 1 := by
    have ht0 : t ≠ 0 := ht.1.ne'
    nlinarith [him, ht.1]
  have hsq : ‖A.R‖ ^ 2 = 1 := by rw [A.unit]; norm_num
  rcases unit_end hsq hsum with h1 | hi
  · exact A.ne h1
  · have hne : A.γ A.r ≠ A.γ A.c :=
      A.inj A.r A.c A.data.rc A.data.short
    rw [A.data.atR, A.data.atC, hi] at hne
    exact hne rfl

/-- A half-integer phase at `r` is likewise impossible, since
`cross P (P*R) R = cross P (P*R) i` for `‖R‖ = 1`, so the
endpoint phases differ by an integer (`Reading.turn`) and
half-integrality at `r` would give half-integrality at
`c`. -/
theorem phi_r_not_half_integer (A : Reading) :
    ∀ n : ℤ, A.φ A.r ≠ 1 / 2 + n := by
  intro n hn
  obtain ⟨m, -, hm⟩ := A.turn
  apply phi_c_not_half_integer A (n - m)
  have : A.φ A.c = A.φ A.r - m := by linarith
  rw [this, hn]
  push_cast; ring

/-- There is a half-integer level strictly between the
endpoint phases.  The phases differ by a nonzero integer
and neither is a half-integer, so the open interval between
them, of length at least `1`, contains a half-integer. -/
theorem exists_half_level_between (A : Reading) :
    ∃ n : ℤ, (A.φ A.r < 1 / 2 + n ∧ 1 / 2 + (n : ℝ) < A.φ A.c) ∨
      (A.φ A.c < 1 / 2 + n ∧ 1 / 2 + (n : ℝ) < A.φ A.r) := by
  obtain ⟨m, hm0, hm⟩ := A.turn
  rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
  · -- `φ r < φ c`, gap at least `1`.
    refine ⟨⌊A.φ A.r + 1 / 2⌋, Or.inl ⟨?_, ?_⟩⟩
    · have h1 : (⌊A.φ A.r + 1 / 2⌋ : ℝ) > A.φ A.r - 1 / 2 := by
        have := Int.lt_floor_add_one (A.φ A.r + 1 / 2)
        linarith [Int.floor_le (A.φ A.r + 1 / 2)]
      linarith
    · have h2 : (⌊A.φ A.r + 1 / 2⌋ : ℝ) ≤ A.φ A.r + 1 / 2 :=
        Int.floor_le _
      have hne : (⌊A.φ A.r + 1 / 2⌋ : ℝ) ≠ A.φ A.r + 1 / 2 := by
        intro he
        apply phi_r_not_half_integer A (⌊A.φ A.r + 1 / 2⌋ - 1)
        push_cast; linarith
      have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      have hlt : (⌊A.φ A.r + 1 / 2⌋ : ℝ) < A.φ A.r + 1 / 2 :=
        lt_of_le_of_ne h2 hne
      linarith
  · exact absurd rfl hm0
  · -- `φ c < φ r`, gap at least `1`.
    refine ⟨⌊A.φ A.c + 1 / 2⌋, Or.inr ⟨?_, ?_⟩⟩
    · have h1 : (⌊A.φ A.c + 1 / 2⌋ : ℝ) > A.φ A.c - 1 / 2 := by
        have := Int.lt_floor_add_one (A.φ A.c + 1 / 2)
        linarith [Int.floor_le (A.φ A.c + 1 / 2)]
      linarith
    · have h2 : (⌊A.φ A.c + 1 / 2⌋ : ℝ) ≤ A.φ A.c + 1 / 2 :=
        Int.floor_le _
      have hne : (⌊A.φ A.c + 1 / 2⌋ : ℝ) ≠ A.φ A.c + 1 / 2 := by
        intro he
        apply phi_c_not_half_integer A (⌊A.φ A.c + 1 / 2⌋ - 1)
        push_cast; linarith
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
      have hlt : (⌊A.φ A.c + 1 / 2⌋ : ℝ) < A.φ A.c + 1 / 2 :=
        lt_of_le_of_ne h2 hne
      linarith

/-- The geometric content of `Reading.gap`: the curve meets
the open segment `P--P*R` on both arcs, at a parameter in
`(r, c)` and at a parameter in `(c, r+1)`.  This is the
winding input in usable form; the pass-23 polygon fails it
on both arcs (pass 25), and a repaired design must satisfy
it while preserving `NoExtra`, prediction interiority, and
incoherence. -/
theorem segment_contacts_of_reading (A : Reading) :
    (∃ u ∈ Ioo A.r A.c, Inside P (P * A.R) (A.γ u)) ∧
    (∃ v ∈ Ioo A.c (A.r + 1), Inside P (P * A.R) (A.γ v)) := by
  obtain ⟨n, hlevel⟩ := exists_half_level_between A
  have valid : ∀ t ∈ Icc A.r (A.r + 1),
      A.γ t ≠ P ∧ A.γ t ≠ P * A.R ∧
        Spin (cross P (P * A.R) (A.γ t)) (A.φ t) :=
    fun t _ => A.data.valid t
  constructor
  · obtain ⟨u, hu, -, hinside⟩ := strict_hit A.data.rc.le
      A.data.cont.continuousOn
      (fun t ht => valid t ⟨ht.1, by
        have := A.data.short; linarith [ht.2]⟩)
      rfl rfl hlevel
    exact ⟨u, hu, hinside⟩
  · have hlevel' : (A.φ A.c < 1 / 2 + n ∧
        1 / 2 + (n : ℝ) < A.φ (A.r + 1)) ∨
        (A.φ (A.r + 1) < 1 / 2 + n ∧
          1 / 2 + (n : ℝ) < A.φ A.c) := by
      rw [A.data.per]
      rcases hlevel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    obtain ⟨v, hv, -, hinside⟩ := strict_hit A.data.short.le
      A.data.cont.continuousOn
      (fun t ht => valid t ⟨by
        have := A.data.rc; linarith [ht.1], ht.2⟩)
      rfl rfl hlevel'
    exact ⟨v, hv, hinside⟩

/-- The pass-26 trichotomy with the gap's geometric content
packaged into the protected incoherent branch.  Note the
gap was already present: `UnitPair` takes `A : Reading`.
So the third branch, if realizable, is realizable only by a
curve crossing segment `P--P*R` on both arcs -- exactly the
repaired-design condition -- and a winding proof of
`HalfSubfamily` must exclude the third branch using those
contacts together with `NoExtra` and prediction
interiority. -/
theorem halfSubfamily_or_square_or_protected_incoherent_with_contacts
    (u : UnitPair A k b s d T) (n : NoExtra A b s) :
    HalfSubfamily A k b s d (maximalComponent A k b d) ∨
    Exchange.HasCenteredSquare (range A.γ) ∨
    (¬ HalfSubfamily A k b s d (maximalComponent A k b d) ∧
      (∃ u' ∈ Ioo A.r A.c, Inside P (P * A.R) (A.γ u')) ∧
      (∃ v' ∈ Ioo A.c (A.r + 1),
        Inside P (P * A.R) (A.γ v')) ∧
      (∃ x y : ℝ, (x, y, d) ∈ maximalComponent A k b d ∧
        (x, y, d) ≠ (b, A.c, d) ∧ (x, y, d) ≠ (A.r, s, d) ∧
        ((x < b ∧ y < A.c) ∨ (x < b ∧ s < y) ∨
          (A.r < x ∧ y < A.c) ∨ (A.r < x ∧ s < y))) ∧
      (∃ t ∈ maximalComponent A k b d, d < pivot t) ∧
      (∃ t ∈ maximalComponent A k b d, pivot t < d) ∧
      (∀ δ : ℝ, 0 < δ → ∃ ε > 0,
        ∀ t ∈ maximalComponent A k b d,
          δ ≤ legLength A.γ t → ε ≤ height k t) ∧
      ∀ q ∈ closure (maximalComponent A k b d),
        q ∉ maximalComponent A k b d →
        IsCollapsePoint A.γ q ∧ height k q = 0) := by
  rcases halfSubfamily_or_square_or_protected_incoherent u n with
    h | h | ⟨hhalf, -, houter, hpos, hneg, hfloor, hends⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨hu, hv⟩ := segment_contacts_of_reading A
    exact Or.inr (Or.inr
      ⟨hhalf, hu, hv, houter, hpos, hneg, hfloor, hends⟩)

/-- The phase function alone carries no force.  The folded
arc of pass 19 -- compact, preconnected, ordered,
sign-incoherent, extra wall triple in the straddling region
`NoExtra` permits, height/leg floors -- admits a continuous
phase `φ` with integer turn `φ r - φ c = 1` at the marks
`r = 9/20`, `c = 11/20`, periodic on the traversal interval
`φ (r + 1) = φ r`.  Hence no argument from `T`-topology,
order, region restriction, floors, and an abstract phase
function can force coherence; a winding proof must use the
linkage of `φ` to `γ` through the segment contacts above
and prediction interiority. -/
theorem abstract_phi_turn_incoherent :
    ∃ T : Set Triple, ∃ φ : ℝ → ℝ,
      IsCompact T ∧ IsPreconnected T ∧
      ¬ SignCoherent T 0 ∧
      Continuous φ ∧
      φ (9 / 20) - φ (11 / 20) = 1 ∧
      φ (9 / 20 + 1) = φ (9 / 20) ∧
      (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
        t.2.1 < t.2.2 + 1) ∧
      ∃ h ℓ : Triple → ℝ, Continuous h ∧ Continuous ℓ ∧
        ∀ t ∈ T, 1 ≤ h t ∧ 1 ≤ ℓ t := by
  obtain ⟨T, hcomp, hpre, hinc, horder, -, -, hfloor⟩ :=
    abstract_protected_incoherent
  refine ⟨T, fun t => 1 / 2 + 1 / 2 *
      Real.cos (10 * Real.pi * (t - 9 / 20)),
    hcomp, hpre, hinc, by continuity, ?_, ?_, horder, hfloor⟩
  · have h1 : (10 : ℝ) * Real.pi * (9 / 20 - 9 / 20) = 0 := by
      ring
    have h2 : (10 : ℝ) * Real.pi * (11 / 20 - 9 / 20)
        = Real.pi := by ring
    simp only []
    rw [h1, h2, Real.cos_zero, Real.cos_pi]
    norm_num
  · have h1 : (10 : ℝ) * Real.pi * (9 / 20 + 1 - 9 / 20)
        = 10 * Real.pi := by ring
    have h2 : (10 : ℝ) * Real.pi * (9 / 20 - 9 / 20) = 0 := by
      ring
    simp only []
    rw [h1, h2, Real.cos_zero]
    have : Real.cos (10 * Real.pi) = 1 := by
      rw [show (10 : ℝ) * Real.pi = ((5 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_nat_mul_two_pi]
    rw [this]

/-- The other endpoint phase difference is also an integer:
`cross P (P*R) (i*R) = cross P (P*R) 1` by the swap
symmetry, since `swap R 1 = i*R`. -/
theorem phi_s_sub_phi_b_int (u : UnitPair A k b s d T) :
    ∃ m : ℤ, A.φ s - A.φ b = m := by
  have hs := (A.data.valid s).2.2
  have hb := (A.data.valid b).2.2
  rw [u.last_mark] at hs
  rw [u.one] at hb
  have hcross : cross P (P * A.R) (Complex.I * A.R)
      = cross P (P * A.R) 1 := by
    have hswap : swap A.R 1 = Complex.I * A.R := by
      simp [swap]
    rw [← hswap]
    exact swap_cross A.unit 1
  rw [hcross] at hs
  have hne : cross P (P * A.R) 1 ≠ 0 := by
    rw [cross]
    apply mul_ne_zero
    · simp [P, Complex.ext_iff]
    · intro hconj
      have he : (1 : ℂ) - P * A.R = 0 := by
        have h2 := congrArg (starRingEnd ℂ) hconj
        simpa using h2
      have hnorm : ‖P * A.R‖ = 1 := by
        have h3 : P * A.R = 1 := by
          have h4 := congrArg (fun z => 1 - z) he
          simpa using h4
        rw [h3]; simp
      rw [norm_mul, A.unit, mul_one] at hnorm
      have hPnorm : ‖P‖ = Real.sqrt 2 := by
        rw [P, Complex.norm_eq_sqrt_sq_add_sq]
        norm_num
      rw [hPnorm] at hnorm
      norm_num [Real.sqrt_eq_one] at hnorm
  exact spin_unique hne hs hb

/-- Phase difference along a parent triple:
`Φ t = φ y - φ x`.  This is the quantity a winding proof
must control: at the wall parents it changes by `m - n`,
where `n = φ r - φ c ≠ 0` is the gap turn and
`m = φ s - φ b` is the other endpoint turn. -/
def phaseDiff (A : Reading) (t : Triple) : ℝ :=
  A.φ t.2.1 - A.φ t.1

/-- The phase difference at the wall parents satisfies
`Φ Rr = m - n - Φ L`, where `n = φ r - φ c ≠ 0` is the gap
turn and `m = φ s - φ b` is the other endpoint turn.  In
particular, if the wing turn `m` vanishes -- as it does in
the pass-23 polygon, where `φ` is nearly constant and
`Φ L ≈ -0.003` -- the gap forces `Φ` to change by
approximately a full turn along the maximal component
joining the wall parents.  Bounding that change using
`NoExtra` and prediction interiority, or showing it can
only happen inside one pivot half, is the exact missing
coupling; it is not supplied by the package formalism. -/
theorem phaseDiff_wall_change (u : UnitPair A k b s d T) :
    ∃ m n : ℤ, n ≠ 0 ∧ A.φ s - A.φ b = m ∧
      A.φ A.r - A.φ A.c = n ∧
      phaseDiff A (A.r, s, d)
        = m - n - phaseDiff A (b, A.c, d) := by
  obtain ⟨m, hm⟩ := phi_s_sub_phi_b_int u
  obtain ⟨n, hn0, hn⟩ := A.turn
  refine ⟨m, n, hn0, hm, hn, ?_⟩
  unfold phaseDiff
  simp only []
  linear_combination hm - hn

/-- Conditional form of the missing coupling, with the extra
hypotheses named exactly: if the wing turn vanishes and the
left wall phase difference is at most `1/4` in absolute
value, `Φ` varies by at least `1/2` somewhere on the maximal
component (in fact at the right wall parent).  Hence a
genuine package with vanishing wing turn and small `Φ L`
must exhibit coordinate excursion through the crossing
strands changing `Φ` by about a full turn, or the wing turn
must cancel the gap turn.  Neither alternative is excluded
by `NoExtra` or prediction interiority as currently
formalized, and a bound `|Φ t - Φ L| < 1/2` on the component
would contradict the package outright rather than prove
`HalfSubfamily`. -/
theorem phaseDiff_variation_of_gap (u : UnitPair A k b s d T)
    (hm : A.φ s - A.φ b = 0)
    (hL : |phaseDiff A (b, A.c, d)| ≤ 1 / 4) :
    ∃ t ∈ maximalComponent A k b d,
      1 / 2 ≤ |phaseDiff A t - phaseDiff A (b, A.c, d)| := by
  obtain ⟨m, n, hn0, hm_eq, -, hchange⟩ :=
    phaseDiff_wall_change u
  have hm0 : m = 0 := by
    rw [hm] at hm_eq
    exact_mod_cast hm_eq.symm
  refine ⟨(A.r, s, d), (maximalComponent_unitPair u).right, ?_⟩
  rw [hchange, hm0]
  simp only [Int.cast_zero, zero_sub]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn0
  have htri : |(n : ℝ)| - 2 * |phaseDiff A (b, A.c, d)|
      ≤ |-(n : ℝ) - phaseDiff A (b, A.c, d)
          - phaseDiff A (b, A.c, d)| := by
    have h := abs_abs_sub_abs_le_abs_sub (-(n : ℝ))
      (2 * phaseDiff A (b, A.c, d))
    have h2 : |2 * phaseDiff A (b, A.c, d)|
        = 2 * |phaseDiff A (b, A.c, d)| := by
      rw [abs_mul]; norm_num
    have h3 : -(n : ℝ) - 2 * phaseDiff A (b, A.c, d)
        = -(n : ℝ) - phaseDiff A (b, A.c, d)
          - phaseDiff A (b, A.c, d) := by ring
    rw [h3, abs_neg, h2] at h
    exact le_trans (le_abs_self _) h
  linarith [hn1, hL, htri]

end SquarePeg.GapWinding
end
