import SquarePeg.PhasePivotBound

/-!
# Wing-arc winding bound from Jordan separation

Thirty-second pass (December 25).  Pass 31 completed the
wing algebra (`α = φ r - φ b`, `β = φ s - φ c`, gap turn
`n ≠ 0`, `m = α + β - n`, variation `β - α`) and killed
every bound on `β - α` as a formalism, leaving the
`φ`-`γ` linkage as the only possible source.  Independent
analysis proposed the Jordan-loop coupling: `NoExtra`
makes `γ[b,r] ∪ (-i γ[c,s])` an embedded Jordan loop (both
arcs run `1 → R`), so `α` minus the opposite wing's
rotated-prediction increment
`β⁽ⁱ⁾ = Δ arg((γ - iP)/(γ - iPR))/2π` along `γ[c,s]` is
the winding difference `wind_J(P) - wind_J(PR) ∈ {-1,0,1}`.
This pass formalizes the coupling's exact content and
tests whether it bounds the winding sector.

Pass criteria, stated in advance.  Close: the coupling
`α - β⁽ⁱ⁾ ∈ {-1,0,1}` (and its symmetric form) proved
from the definitions, with a bound on the sector `v - u`
or `β - α` derived from coupling plus `T`-joining,
`NoExtra`, and interiority.  Kill: the coupling holds but
the sector is unbounded (double-spiral model or design),
or the coupling needs Jordan/winding input that is not
available, with the exact gap named.  Conditional: the
coupling conditional on named Jordan/winding hypotheses,
shown sufficient for what it actually implies.

Verdict: conditional, with the sector bound killed even
granting the coupling.  What is proved unconditionally:
the two wing loops are embedded -- each wing arc is
injective and meets the rotated opposite arc only at the
shared endpoints (`wing_loop_meet`, `wing_loop_meet'`),
using either `Clear` half of `NoExtra` alone plus mark
injectivity (in fact each rotated wing arc meets the
whole curve only at its endpoints,
`wing_rotated_mem_range`); the cross-rotation identities
(`cross_neg_I_mul`, `cross_I_mul`) identifying the
rotated-prediction phase with the phase along the rotated
arc; and the integer part of the coupling
(`alpha_sub_rotIncRight_int`, `beta_sub_rotIncLeft_int`):
`α - β⁽ⁱ⁾` and `β - α⁽⁺ⁱ⁾` are integers, provided the
curve avoids the rotated predictions `iP, iPR` on the
right wing and `-iP, -iPR` on the left wing -- an
avoidance the package does not supply (`ρ (iP) ≠ 0` is
exactly the missing sign; the rotated arc can a priori
pass through `P`, where winding is undefined).  The
`{-1,0,1}` bound itself is Jordan winding for the
embedded loop -- winding numbers of an embedded loop
around two points off it, constant on complementary
components, values in `{0, ±1}` -- and no Jordan curve
theorem or winding-number API exists in Mathlib or the
repo, so it is isolated as the named hypothesis
`JordanLoopBound`, with its exact consequence recorded
(`abs_alpha_sub_rotIncRight_le_one`): tentacle matching,
`|α - β⁽ⁱ⁾| ≤ 1`, i.e. the rotated increment tracks `α`.

But coupling does not bound the sector, even in exact
form: `β⁽ⁱ⁾` is not `β`.  Abstractly
(`abstract_coupling_no_bound`) the folded arc carries
phase data with gap turn `1`, wing turn `0`, exact
coupling `α - β⁽ⁱ⁾ = 0` and `β - α⁽⁺ⁱ⁾ = 0`, floors, and
`β - α` below any bound: the tentacle sector `(k, 0)`
with `α ≈ k`, `β ≈ 0`, `β⁽ⁱ⁾ ≈ k` is consistent with
the coupling, the normalizations' sector being its
`k = 1` case.  A genuine sector bound must therefore
come from `T`-joining breaking on the spiral locus
sheets, or from a linking invariant -- not from Jordan
separation of the wing loop alone.  Route (2), C4, and
ROOT remain open.
-/

noncomputable section
namespace SquarePeg.WingWinding
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

private theorem coe_one_I : ((1 : I) : ℝ) = 1 := by norm_num

private theorem coe_zero_I : ((0 : I) : ℝ) = 0 := by norm_num

/-- Cross-rotation identity, right wing: the phase along
the rotated arc `-iγ` at predictions `P, P*R` is the
phase along `γ` at the rotated predictions `iP, i(P*R)`,
exactly, as complex numbers. -/
theorem cross_neg_I_mul (z : ℂ) :
    cross P (P * A.R) (-Complex.I * z)
      = cross (Complex.I * P) (Complex.I * (P * A.R)) z := by
  unfold cross
  apply Complex.ext <;> simp [Complex.ext_iff] <;> ring

/-- Cross-rotation identity, left wing: the phase along
the rotated arc `iγ` at predictions `P, P*R` is the phase
along `γ` at the rotated predictions `-iP, -i(P*R)`. -/
theorem cross_I_mul (z : ℂ) :
    cross P (P * A.R) (Complex.I * z)
      = cross (-Complex.I * P) (-Complex.I * (P * A.R)) z := by
  unfold cross
  apply Complex.ext <;> simp [Complex.ext_iff] <;> ring

/-- Each wing arc is injective: the wing intervals have
length below one period, so mark injectivity applies. -/
theorem injOn_left_wing (u : UnitPair A k b s d T) :
    InjOn A.γ (Icc b A.r) := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (A.inj x y h (by linarith [hx.1, hx.2, hy.1, hy.2, hdb, hrc, hsd, u.br, u.cs]))
  · exact h
  · exact absurd hxy.symm (A.inj y x h (by linarith [hx.1, hx.2, hy.1, hy.2, hdb, hrc, hsd, u.br, u.cs]))

/-- The right wing arc is injective. -/
theorem injOn_right_wing (u : UnitPair A k b s d T) :
    InjOn A.γ (Icc A.c s) := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (A.inj x y h (by linarith [hx.1, hx.2, hy.1, hy.2, hdb, hrc, hsd, u.br, u.cs]))
  · exact h
  · exact absurd hxy.symm
      (A.inj y x h (by linarith [hx.1, hx.2, hy.1, hy.2, hdb, hrc, hsd, u.br, u.cs]))

/-- The wing loop is embedded, first form: the left wing
arc `γ[b,r]` meets the rotated right wing arc
`-i γ[c,s]` only at the shared endpoints `1` and `R`,
i.e. only for `(x, y) = (b, c)` or `(r, s)`.  Interior
contact is excluded by the left `Clear` half of
`NoExtra` alone (`i γ x = γ y` would put a quarter turn
of a left-wing point on the curve); endpoint contact is
excluded by injectivity.  No Jordan theorem is used --
this is the embeddedness input such a theorem would
consume. -/
theorem wing_loop_meet (u : UnitPair A k b s d T)
    (n : Transport.NoExtra A b s)
    {x y : ℝ} (hx : x ∈ Icc b A.r) (hy : y ∈ Icc A.c s)
    (h : A.γ x = -Complex.I * A.γ y) :
    (x = b ∧ y = A.c) ∨ (x = A.r ∧ y = s) := by
  obtain ⟨hdb, hrc, hsd⟩ := u.axes
  by_cases hxb : x = b
  · left
    refine ⟨hxb, ?_⟩
    have hyi : A.γ y = Complex.I := by
      have h1 : (1 : ℂ) = -Complex.I * A.γ y := by
        rw [hxb, u.one] at h
        exact h
      have h2 := congrArg (fun z => Complex.I * z) h1
      dsimp only at h2
      rw [mul_one, ← mul_assoc] at h2
      simpa using h2.symm
    exact injOn_right_wing u hy ⟨le_rfl, u.cs.le⟩
      (by rw [hyi, A.data.atC])
  by_cases hxr : x = A.r
  · right
    refine ⟨hxr, ?_⟩
    have hyi : A.γ y = Complex.I * A.R := by
      have h1 : A.R = -Complex.I * A.γ y := by
        rw [hxr, A.data.atR] at h
        exact h
      have h2 := congrArg (fun z => Complex.I * z) h1
      dsimp only at h2
      rw [← mul_assoc] at h2
      simpa using h2.symm
    exact injOn_right_wing u hy ⟨u.cs.le, le_rfl⟩
      (by rw [hyi, u.last_mark])
  · exfalso
    have hxIoo : x ∈ Ioo b A.r :=
      ⟨hx.1.lt_of_ne' hxb, hx.2.lt_of_ne hxr⟩
    apply n.1 x hxIoo
    refine ⟨y, ?_⟩
    rw [h, ← mul_assoc]
    simp

/-- The wing loop is embedded, second form: the right
wing arc `γ[c,s]` meets the rotated left wing arc
`i γ[b,r]` only at the shared endpoints `i` and `iR`.
Again only the left `Clear` half of `NoExtra` is used. -/
theorem wing_loop_meet' (u : UnitPair A k b s d T)
    (n : Transport.NoExtra A b s)
    {x y : ℝ} (hx : x ∈ Icc b A.r) (hy : y ∈ Icc A.c s)
    (h : A.γ y = Complex.I * A.γ x) :
    (x = b ∧ y = A.c) ∨ (x = A.r ∧ y = s) := by
  by_cases hxb : x = b
  · left
    refine ⟨hxb, ?_⟩
    have hyi : A.γ y = Complex.I := by
      rw [h, hxb, u.one, mul_one]
    exact injOn_right_wing u hy ⟨le_rfl, u.cs.le⟩
      (by rw [hyi, A.data.atC])
  by_cases hxr : x = A.r
  · right
    refine ⟨hxr, ?_⟩
    have hyi : A.γ y = Complex.I * A.R := by
      rw [h, hxr, A.data.atR]
    exact injOn_right_wing u hy ⟨u.cs.le, le_rfl⟩
      (by rw [hyi, u.last_mark])
  · exfalso
    have hxIoo : x ∈ Ioo b A.r :=
      ⟨hx.1.lt_of_ne' hxb, hx.2.lt_of_ne hxr⟩
    exact n.1 x hxIoo ⟨y, h⟩

/-- Stronger one-`Clear` form: the rotated right wing
arc `-i γ[c,s]` meets the whole curve only at its
endpoints `1, R`, and the rotated left wing arc
`i γ[b,r]` only at `i, iR`.  Each is one half of
`NoExtra` restated; the two halves are redundant for
embedding the wing loop. -/
theorem wing_rotated_mem_range
    (n : Transport.NoExtra A b s)
    {x y : ℝ} (hx : x ∈ Icc b A.r) (hy : y ∈ Icc A.c s)
    (h₁ : -Complex.I * A.γ y ∈ range A.γ)
    (h₂ : Complex.I * A.γ x ∈ range A.γ) :
    (y = A.c ∨ y = s) ∧ (x = b ∨ x = A.r) := by
  constructor
  · by_contra h
    push_neg at h
    exact n.2 y ⟨hy.1.lt_of_ne' h.1, hy.2.lt_of_ne h.2⟩ h₁
  · by_contra h
    push_neg at h
    exact n.1 x ⟨hx.1.lt_of_ne' h.1, hx.2.lt_of_ne h.2⟩ h₂

/-- A spin lift reads as a bearing: `Spin z t` with
`z ≠ 0` gives `Circle.exp (2πt) = bearing z`. -/
theorem exp_eq_bearing_of_spin {z : ℂ} {t : ℝ}
    (hz : z ≠ 0) (h : Spin z t) :
    Circle.exp (2 * π * t) = bearing z := by
  apply Circle.ext
  rw [C4Realization.coe_bearing hz, Circle.coe_exp]
  unfold Spin at h
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hz)), mul_comm]
  exact h

/-- The rotated-prediction increment along the right
wing, in turns: `β⁽ⁱ⁾ = Δ arg((γ - iP)/(γ - iPR))/2π`
along `γ[c,s]`, defined via the argument-change lift.
It is the phase increment along the rotated arc
`-i γ[c,s]` at predictions `P, P*R` by
`cross_neg_I_mul`.  Meaningful only when the curve
avoids `iP, i(P*R)` on the wing; otherwise the change
is the junk value `0`. -/
def rotIncRight (A : Reading) (s : ℝ) : ℝ :=
  Mirror.change (fun t : I =>
    cross (Complex.I * P) (Complex.I * (P * A.R))
      (A.γ (A.c + t * (s - A.c)))) / (2 * π)

/-- The rotated-prediction increment along the left
wing, in turns: `α⁽⁺ⁱ⁾ = Δ arg((γ + iP)/(γ + iPR))/2π`
along `γ[b,r]`, the phase increment along the rotated
arc `i γ[b,r]` at predictions `P, P*R`. -/
def rotIncLeft (A : Reading) (b : ℝ) : ℝ :=
  Mirror.change (fun t : I =>
    cross (-Complex.I * P) (-Complex.I * (P * A.R))
      (A.γ (b + t * (A.r - b)))) / (2 * π)

private theorem continuous_cross_curve {Q₁ Q₂ : ℂ} :
    Continuous fun t => cross Q₁ Q₂ (A.γ t) := by
  unfold cross
  exact (A.cg.sub continuous_const).mul
    ((Complex.continuous_conj).comp (A.cg.sub continuous_const))

private theorem cross_ne_zero_of_avoid {Q₁ Q₂ z : ℂ}
    (h₁ : z ≠ Q₁) (h₂ : z ≠ Q₂) : cross Q₁ Q₂ z ≠ 0 := by
  unfold cross
  exact mul_ne_zero (sub_ne_zero.mpr h₁)
    (star_ne_zero.mpr (sub_ne_zero.mpr h₂))

/-- Integer coupling, right form: `α - β⁽ⁱ⁾` is an
integer, provided the curve avoids the rotated
predictions `iP, i(P*R)` on the right wing (equivalently
the rotated arc `-i γ[c,s]` avoids `P, P*R`, so the loop
winding is defined).  The avoidance is not supplied by
the package: `Reading.valid` excludes only `P, P*R`
themselves, and `ρ (iP) ≠ 0` is exactly the missing
sign.  The proof is endpoint bearing comparison: both
arcs have the same endpoint cross values by
`cross_neg_I_mul`, so their argument changes differ by
a whole number of turns. -/
theorem alpha_sub_rotIncRight_int (u : UnitPair A k b s d T)
    (havoid : ∀ t ∈ Icc A.c s,
      A.γ t ≠ Complex.I * P ∧ A.γ t ≠ Complex.I * (P * A.R)) :
    ∃ j : ℤ, (A.φ A.r - A.φ b) - rotIncRight A s = j := by
  -- Left arc: argument change is `2π α`.
  have hleft_clear : Mirror.Clear (fun t : I =>
      cross P (P * A.R) (A.γ (b + t * (A.r - b)))) := by
    refine ⟨continuous_cross_curve.comp
      (continuous_const.add
        (continuous_subtype_val.mul continuous_const)), fun t => ?_⟩
    exact cross_ne_zero_of_avoid
      (A.data.valid _).1 (A.data.valid _).2.1
  have hleft_reads : Mirror.Reads (fun t : I =>
        cross P (P * A.R) (A.γ (b + t * (A.r - b))))
      (fun t : I => 2 * π * A.φ (b + t * (A.r - b))) := by
    refine ⟨continuous_const.mul
      (A.data.cont.comp (continuous_const.add
        (continuous_subtype_val.mul continuous_const))), fun t => ?_⟩
    exact exp_eq_bearing_of_spin
      (cross_ne_zero_of_avoid
        (A.data.valid _).1 (A.data.valid _).2.1)
      (A.data.valid _).2.2
  have hleft_change : Mirror.change (fun t : I =>
        cross P (P * A.R) (A.γ (b + t * (A.r - b))))
      = 2 * π * (A.φ A.r - A.φ b) := by
    rw [hleft_reads.eval]
    simp only [coe_one_I, coe_zero_I, one_mul, zero_mul,
      add_zero]
    rw [show b + (A.r - b) = A.r by ring]
    ring
  -- Right rotated arc: endpoint cross values match.
  have hright_clear : Mirror.Clear (fun t : I =>
      cross (Complex.I * P) (Complex.I * (P * A.R))
        (A.γ (A.c + t * (s - A.c)))) := by
    refine ⟨continuous_cross_curve.comp
      (continuous_const.add
        (continuous_subtype_val.mul continuous_const)), fun t => ?_⟩
    have hmem : A.c + t * (s - A.c) ∈ Icc A.c s := by
      constructor
      · have h1 : (0 : ℝ) ≤ t * (s - A.c) :=
          mul_nonneg t.2.1 (by linarith [u.cs])
        linarith
      · have h1 : t * (s - A.c) ≤ s - A.c := by
          nth_rewrite 2 [← one_mul (s - A.c)]
          exact mul_le_mul_of_nonneg_right t.2.2
            (by linarith [u.cs])
        linarith
    exact cross_ne_zero_of_avoid
      (havoid _ hmem).1 (havoid _ hmem).2
  have hend1 : cross (Complex.I * P) (Complex.I * (P * A.R))
        (A.γ (A.c + (1 : I) * (s - A.c)))
      = cross P (P * A.R) A.R := by
    rw [coe_one_I, one_mul]
    rw [show A.c + (s - A.c) = s by ring, u.last_mark,
      ← cross_neg_I_mul (A := A) (Complex.I * A.R)]
    congr 2
    simp [← mul_assoc]
  have hend0 : cross (Complex.I * P) (Complex.I * (P * A.R))
        (A.γ (A.c + (0 : I) * (s - A.c)))
      = cross P (P * A.R) 1 := by
    simp only [coe_zero_I, zero_mul, add_zero]
    rw [A.data.atC, ← cross_neg_I_mul (A := A) Complex.I]
    congr 2
    simp [← mul_assoc]
  have hexp_eq : Circle.exp (2 * π * (A.φ A.r - A.φ b))
      = Circle.exp (2 * π * rotIncRight A s) := by
    have h1 := hleft_clear.exp
    rw [hleft_change] at h1
    have h2 := hright_clear.exp
    rw [hend1, hend0] at h2
    have h3 : cross P (P * A.R)
          (A.γ (b + ((1 : I) : ℝ) * (A.r - b)))
        = cross P (P * A.R) A.R := by
      rw [coe_one_I, one_mul]
      rw [show b + (A.r - b) = A.r by ring, A.data.atR]
    have h4 : cross P (P * A.R)
          (A.γ (b + ((0 : I) : ℝ) * (A.r - b)))
        = cross P (P * A.R) 1 := by
      simp only [coe_zero_I, zero_mul, add_zero]
      rw [u.one]
    rw [h3, h4] at h1
    rw [h1, ← h2]
    unfold rotIncRight
    congr 1
    field_simp
  have hexp1 : Circle.exp
      (2 * π * ((A.φ A.r - A.φ b) - rotIncRight A s)) = 1 := by
    rw [mul_sub, Circle.exp_sub, hexp_eq, div_self']
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.mp hexp1
  exact ⟨j, mul_left_cancel₀ two_pi_pos.ne' (by
    rw [hj]; ring)⟩

/-- Integer coupling, left form: `β - α⁽⁺ⁱ⁾` is an
integer, provided the curve avoids `-iP, -i(P*R)` on the
left wing.  Same endpoint bearing comparison, via
`cross_I_mul`. -/
theorem beta_sub_rotIncLeft_int (u : UnitPair A k b s d T)
    (havoid : ∀ t ∈ Icc b A.r,
      A.γ t ≠ -Complex.I * P
        ∧ A.γ t ≠ -Complex.I * (P * A.R)) :
    ∃ j : ℤ, (A.φ s - A.φ A.c) - rotIncLeft A b = j := by
  have hright_reads : Mirror.Reads (fun t : I =>
        cross P (P * A.R) (A.γ (A.c + t * (s - A.c))))
      (fun t : I => 2 * π * A.φ (A.c + t * (s - A.c))) := by
    refine ⟨continuous_const.mul
      (A.data.cont.comp (continuous_const.add
        (continuous_subtype_val.mul continuous_const))), fun t => ?_⟩
    exact exp_eq_bearing_of_spin
      (cross_ne_zero_of_avoid
        (A.data.valid _).1 (A.data.valid _).2.1)
      (A.data.valid _).2.2
  have hright_clear : Mirror.Clear (fun t : I =>
      cross P (P * A.R) (A.γ (A.c + t * (s - A.c)))) :=
    ⟨continuous_cross_curve.comp
      (continuous_const.add
        (continuous_subtype_val.mul continuous_const)),
     fun t => cross_ne_zero_of_avoid
      (A.data.valid _).1 (A.data.valid _).2.1⟩
  have hright_change : Mirror.change (fun t : I =>
        cross P (P * A.R) (A.γ (A.c + t * (s - A.c))))
      = 2 * π * (A.φ s - A.φ A.c) := by
    rw [hright_reads.eval]
    simp only [coe_one_I, coe_zero_I, one_mul, zero_mul,
      add_zero]
    rw [show A.c + (s - A.c) = s by ring]
    ring
  have hleft_clear : Mirror.Clear (fun t : I =>
      cross (-Complex.I * P) (-Complex.I * (P * A.R))
        (A.γ (b + t * (A.r - b)))) := by
    refine ⟨continuous_cross_curve.comp
      (continuous_const.add
        (continuous_subtype_val.mul continuous_const)), fun t => ?_⟩
    have hmem : b + t * (A.r - b) ∈ Icc b A.r := by
      constructor
      · have h1 : (0 : ℝ) ≤ t * (A.r - b) :=
          mul_nonneg t.2.1 (by linarith [u.br])
        linarith
      · have h1 : t * (A.r - b) ≤ A.r - b := by
          nth_rewrite 2 [← one_mul (A.r - b)]
          exact mul_le_mul_of_nonneg_right t.2.2
            (by linarith [u.br])
        linarith
    exact cross_ne_zero_of_avoid
      (havoid _ hmem).1 (havoid _ hmem).2
  have hend1 : cross (-Complex.I * P) (-Complex.I * (P * A.R))
        (A.γ (b + (1 : I) * (A.r - b)))
      = cross P (P * A.R) (Complex.I * A.R) := by
    rw [coe_one_I, one_mul]
    rw [show b + (A.r - b) = A.r by ring, A.data.atR,
      ← cross_I_mul (A := A) A.R]
  have hend0 : cross (-Complex.I * P) (-Complex.I * (P * A.R))
        (A.γ (b + (0 : I) * (A.r - b)))
      = cross P (P * A.R) Complex.I := by
    simp only [coe_zero_I, zero_mul, add_zero]
    rw [u.one, ← cross_I_mul (A := A) 1, mul_one]
  have hexp_eq : Circle.exp (2 * π * (A.φ s - A.φ A.c))
      = Circle.exp (2 * π * rotIncLeft A b) := by
    have h1 := hright_clear.exp
    rw [hright_change] at h1
    have h2 := hleft_clear.exp
    rw [hend1, hend0] at h2
    have h3 : cross P (P * A.R)
          (A.γ (A.c + ((1 : I) : ℝ) * (s - A.c)))
        = cross P (P * A.R) (Complex.I * A.R) := by
      rw [coe_one_I, one_mul]
      rw [show A.c + (s - A.c) = s by ring, u.last_mark]
    have h4 : cross P (P * A.R)
          (A.γ (A.c + ((0 : I) : ℝ) * (s - A.c)))
        = cross P (P * A.R) Complex.I := by
      simp only [coe_zero_I, zero_mul, add_zero]
      rw [A.data.atC]
    rw [h3, h4] at h1
    rw [h1, ← h2]
    unfold rotIncLeft
    congr 1
    field_simp
  have hexp1 : Circle.exp
      (2 * π * ((A.φ s - A.φ A.c) - rotIncLeft A b)) = 1 := by
    rw [mul_sub, Circle.exp_sub, hexp_eq, div_self']
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.mp hexp1
  exact ⟨j, mul_left_cancel₀ two_pi_pos.ne' (by
    rw [hj]; ring)⟩

/-- Avoidance of a rotated prediction is exactly a
sector sign: the curve avoids `iP` everywhere iff
`ρ (iP) ≠ 0`, since `ρ` vanishes exactly on the curve.
The package gives no sign for `ρ (iP)`, `ρ (i(P*R))`,
`ρ (-iP)`, or `ρ (-i(P*R))`; that is the exact extra
input the coupling's winding interpretation needs. -/
theorem avoid_iff_rho_ne_zero {Z : ℂ} :
    (∀ t, A.γ t ≠ Z) ↔ k.ρ Z ≠ 0 := by
  constructor
  · intro h hρ
    obtain ⟨t, ht⟩ := (k.boundary Z).mp hρ
    exact h t ht
  · intro h t ht
    apply h
    rw [k.boundary]
    exact ⟨t, ht⟩

/-- The Jordan winding bound, named as a hypothesis:
the integer couplings are in fact in `{-1, 0, 1}`.
Geometrically this is `wind_J(P) - wind_J(P*R)` for the
embedded wing loop `J` (embeddedness is
`wing_loop_meet`): winding numbers of an embedded loop
are constant on complementary components with values in
`{0, ±1}`, so the difference at two points off the loop
lies in `{-1, 0, 1}`.  No Jordan curve theorem or
winding-number API exists in Mathlib or the repo, so
this is isolated here rather than derived. -/
def JordanLoopBound (A : Reading) (b s : ℝ) : Prop :=
  ((A.φ A.r - A.φ b) - rotIncRight A s = -1
    ∨ (A.φ A.r - A.φ b) - rotIncRight A s = 0
    ∨ (A.φ A.r - A.φ b) - rotIncRight A s = 1)
  ∧ ((A.φ s - A.φ A.c) - rotIncLeft A b = -1
    ∨ (A.φ s - A.φ A.c) - rotIncLeft A b = 0
    ∨ (A.φ s - A.φ A.c) - rotIncLeft A b = 1)

/-- Exact consequence of the Jordan bound: tentacle
matching.  The rotated increment tracks the wing
increment within one turn.  Note it tracks `α`, not
`β`: the coupling constrains `β⁽ⁱ⁾`, a quantity the
sector algebra does not otherwise see. -/
theorem abs_alpha_sub_rotIncRight_le_one
    (h : JordanLoopBound A b s) :
    |(A.φ A.r - A.φ b) - rotIncRight A s| ≤ 1
      ∧ |(A.φ s - A.φ A.c) - rotIncLeft A b| ≤ 1 := by
  constructor
  · rcases h.1 with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  · rcases h.2 with h1 | h1 | h1 <;> rw [h1] <;> norm_num

/-- Coupling does not bound the sector, even in exact
form: for every bound `C`, the folded arc -- compact,
preconnected, sign-incoherent, ordered, height/leg
floors -- carries a continuous periodic phase with gap
turn `1` and vanishing wing turn, together with rotated
increments satisfying the coupling *exactly*
(`α - β⁽ⁱ⁾ = 0`, `β - α⁽⁺ⁱ⁾ = 0`, hence the Jordan
bound), while the wall variation `β - α` is below `C`
and `Φ L` above `C`.  The tentacle sector `(k, 0)` --
left wing spiralling `k` turns, right wing principal,
rotated increment matching the spiral -- is consistent
with Jordan coupling, `NoExtra` region data, and every
formalism constraint isolated so far.  A sector bound
must come from `T`-joining on the spiral locus sheets or
a linking invariant, not from wing-loop Jordan
separation alone. -/
theorem abstract_coupling_no_bound (C : ℝ) :
    ∃ T : Set Triple, ∃ φ : ℝ → ℝ, ∃ βi αi : ℝ,
      IsCompact T ∧ IsPreconnected T ∧
      ¬ SignCoherent T 0 ∧
      Continuous φ ∧ (∀ t, φ (t + 1) = φ t) ∧
      φ (9 / 20) - φ (11 / 20) = 1 ∧
      φ (13 / 20) - φ (7 / 20) = 0 ∧
      (φ (9 / 20) - φ (7 / 20)) - βi = 0 ∧
      (φ (13 / 20) - φ (11 / 20)) - αi = 0 ∧
      (φ (13 / 20) - φ (11 / 20))
        - (φ (9 / 20) - φ (7 / 20)) < C ∧
      C < φ (11 / 20) - φ (7 / 20) ∧
      (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
        t.2.1 < t.2.2 + 1) ∧
      ∃ h ℓ : Triple → ℝ, Continuous h ∧ Continuous ℓ ∧
        ∀ t ∈ T, 1 ≤ h t ∧ 1 ≤ ℓ t := by
  obtain ⟨T, φ, hcomp, hpre, hinc, hcont, hper, hgap,
    hwing, hvar, hΦ, horder, hfloor⟩ :=
    abstract_unbounded_wing_variation C
  exact ⟨T, φ, φ (9 / 20) - φ (7 / 20),
    φ (13 / 20) - φ (11 / 20), hcomp, hpre, hinc, hcont,
    hper, hgap, hwing, sub_self _, sub_self _, hvar, hΦ,
    horder, hfloor⟩

end SquarePeg.WingWinding
end
