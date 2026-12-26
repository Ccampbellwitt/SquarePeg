import SquarePeg.FlatCycle

/-!
# Constructing `H_cyc` from prescribed-direction rhombi:
# what Nielsen/Fung give, and the exact extra input needed

`FlatCycle` formalized `H_cyc` (finitely many loops in
`FlatConfig γ d` permuted up to homotopy by the quarter-turn
`step`, odd total direction winding parity) and proved
`square_of_hcyc`.  This module attacks realizability from the
classical prescribed-direction rhombus theorems:

* **Nielsen (1995)** prescribes a *side* direction: an inscribed
  rhombus with a pair of sides parallel to any prescribed line.
* **Fung** prescribes a *diagonal* direction (with special-corner
  exceptions in some formulations).

Neither theorem is in this repo, and neither is formalized here:
both appear below only as explicitly labelled *hypotheses*
(`PrescribedFlatDirection`, `NielsenSideDirection`).  What is
proved is the exact logical distance from those hypotheses to
`H_cyc`:

1. **Fung-type existence is direction surjectivity, no more.**
   `PrescribedFlatDirection γ d` is equivalent to `flatDir`
   being surjective on `FlatConfig γ d`
   (`prescribedFlatDirection_iff_surjOn`).  Surjectivity alone
   cannot give `H_cyc`: the abstract two-circle countermodel of
   `AlternatingParity` has direction bijective on each sign
   class, is exchanged by `τ`, and has even total odd-winding
   count.  Existence per direction gives no loop, no branch
   structure, and no parity.

2. **Nielsen side direction does not prescribe `flatDir`.**
   The side vectors are `V - W` and `V + W`, and the exact
   identities
   `(‖V‖+‖W‖) • (V ∓ W) = dirVec p * (‖V‖ ∓ i‖W‖)`
   (`sideVecMinus_identity`, `sideVecPlus_identity`) show the
   side direction is `flatDir` rotated by `∓arctan(‖W‖/‖V‖)`,
   an unknown angle in `[0, π/2]` since the diagonal ratio is
   uncontrolled (the rhombus may be arbitrarily flat).  So a
   Nielsen rhombus for side direction `θ` has
   `flatDir = θ ± arctan(‖W‖/‖V‖)` with the correction unknown;
   sweeping `θ` does not sweep `flatDir` with controlled
   winding.

3. **The exact extra input is branch/selection structure with
   oddness.**  A finite family of direction-parametrized
   branches (`DirectionBranchFamily`: continuous
   `s i : Circle → FlatConfig γ d` with
   `flatDir (s i u) = c i * u`), permuted up to homotopy by
   `step`, with an *odd* number of branches, gives `H_cyc`
   (`hcyc_of_directionBranchFamily`), hence a square.  The
   oddness is the Emch parity input; Nielsen/Fung existence
   provides neither the branches, nor finiteness, nor the
   `step`-permutation, nor oddness.

4. **Single-selection form.**  A continuous selection
   `s : Circle → FlatConfig γ d` with `flatDir (s u) = u`,
   together with a homotopy through `FlatConfig γ d` from
   `stepLoop s` to the rotated selection `z ↦ s (i * z)`
   (both lie over the same direction `i * z`; this is a
   fiber-homotopy condition), gives `H_cyc` with one loop
   (`hcyc_of_selection_fiber_homotopy`).  The stronger
   pointwise `τ`-compatibility `step (s u) = s (i * u)` also
   suffices (`hcyc_of_selection_step_compatible`) but is
   already square-strength on its face: it forces
   `imbalance (s (i*u)) = -imbalance (s u)`
   (`imbalance_selection_quarter_turn`), so imbalance vanishes
   somewhere on the quarter arc unless a square is already
   present.

So the construction breaks at exactly three places, none of
which Nielsen/Fung address: (a) no continuous selection or
finite branch structure in the direction parameter; (b) no
uniform control identifying the `step`-image of a rhombus at
direction `θ` with a chosen rhombus at direction `θ + 90°`
(the fiber-homotopy / permutation input); (c) no oddness —
existence per direction is compatible with the even
countermodel.  Realizability of `H_cyc`, and C4/ROOT, remain
open.
-/

noncomputable section
namespace SquarePeg.PrescribedDirection

open Set SquarePeg.CenteredComponent SquarePeg.AlternatingParity
  SquarePeg.FlatCycle
open scoped unitInterval

variable {γ : Circle → ℂ}

/-! ## Side vectors and the Nielsen angle offset -/

/-- First side vector of the rhombus `Z+V, Z+W, Z-V, Z-W`. -/
def sideVecMinus (p : ℂ × ℂ × ℂ) : ℂ := p.2.1 - p.2.2

/-- Second side vector of the rhombus `Z+V, Z+W, Z-V, Z-W`. -/
def sideVecPlus (p : ℂ × ℂ × ℂ) : ℂ := p.2.1 + p.2.2

/-- Exact relation between the first side vector and the
direction vector: `(‖V‖+‖W‖)(V-W) = dirVec p * (‖V‖ - i‖W‖)`.
Hence the side direction is `flatDir` rotated by
`-arctan(‖W‖/‖V‖)`, an unknown angle in `[-π/2, 0]` when the
diagonal ratio is uncontrolled.  This is why Nielsen's
prescribed *side* direction does not prescribe `flatDir`. -/
theorem sideVecMinus_identity {p : ℂ × ℂ × ℂ}
    (hp : (‖p.2.1‖ : ℂ) * p.2.2 =
      (‖p.2.2‖ : ℂ) * Complex.I * p.2.1) :
    ((‖p.2.1‖ + ‖p.2.2‖ : ℝ) : ℂ) * sideVecMinus p =
      dirVec p * ((‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)) := by
  unfold sideVecMinus dirVec
  push_cast
  linear_combination -(1 - Complex.I) * hp +
    ((‖p.2.2‖ : ℂ) * p.2.1 - (‖p.2.2‖ : ℂ) * p.2.2) * Complex.I_sq

/-- Exact relation for the second side vector:
`(‖V‖+‖W‖)(V+W) = dirVec p * (‖V‖ + i‖W‖)`, so its direction
is `flatDir` rotated by `+arctan(‖W‖/‖V‖)`. -/
theorem sideVecPlus_identity {p : ℂ × ℂ × ℂ}
    (hp : (‖p.2.1‖ : ℂ) * p.2.2 =
      (‖p.2.2‖ : ℂ) * Complex.I * p.2.1) :
    ((‖p.2.1‖ + ‖p.2.2‖ : ℝ) : ℂ) * sideVecPlus p =
      dirVec p * ((‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)) := by
  unfold sideVecPlus dirVec
  push_cast
  linear_combination (1 + Complex.I) * hp +
    ((‖p.2.2‖ : ℂ) * p.2.1 + (‖p.2.2‖ : ℂ) * p.2.2) * Complex.I_sq

/-- Side vectors do not vanish at a positive diameter floor:
`V = ±W` with the polynomial relation forces `V = W = 0`. -/
theorem sideVecMinus_ne_zero {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    sideVecMinus p ≠ 0 := by
  intro hzero
  obtain ⟨hmax, heq, -⟩ := hp
  have hVW : p.2.1 = p.2.2 := sub_eq_zero.mp hzero
  have hnorm : ‖p.2.1‖ = ‖p.2.2‖ := by rw [hVW]
  have hVpos : 0 < ‖p.2.1‖ := by
    have h := hmax
    rw [← hnorm, max_self] at h
    exact lt_of_lt_of_le hd h
  have h1 : (‖p.2.1‖ : ℂ) * p.2.1 =
      Complex.I * ((‖p.2.1‖ : ℂ) * p.2.1) := by
    calc (‖p.2.1‖ : ℂ) * p.2.1
        = (‖p.2.1‖ : ℂ) * p.2.2 := by rw [hVW]
      _ = (‖p.2.2‖ : ℂ) * Complex.I * p.2.1 := heq
      _ = Complex.I * ((‖p.2.1‖ : ℂ) * p.2.1) := by
          rw [← hnorm]; ring
  have h2 : ((‖p.2.1‖ : ℂ) * p.2.1) * (1 - Complex.I) = 0 := by
    linear_combination h1
  have hne : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h3 : (‖p.2.1‖ : ℂ) * p.2.1 = 0 :=
    (mul_eq_zero.mp h2).resolve_right hne
  have hVne : (‖p.2.1‖ : ℂ) ≠ 0 := by exact_mod_cast hVpos.ne'
  have : p.2.1 = 0 := (mul_eq_zero.mp h3).resolve_left hVne
  simp [this] at hVpos

theorem sideVecPlus_ne_zero {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    sideVecPlus p ≠ 0 := by
  intro hzero
  obtain ⟨hmax, heq, -⟩ := hp
  have hVW : p.2.2 = -p.2.1 := by
    have h : p.2.1 + p.2.2 = 0 := hzero
    exact eq_neg_of_add_eq_zero_right h
  have hnorm : ‖p.2.2‖ = ‖p.2.1‖ := by rw [hVW]; simp
  have hVpos : 0 < ‖p.2.1‖ := by
    have h := hmax
    rw [hnorm, max_self] at h
    exact lt_of_lt_of_le hd h
  have h1 : (‖p.2.1‖ : ℂ) * p.2.1 =
      -Complex.I * ((‖p.2.1‖ : ℂ) * p.2.1) := by
    have h2 : (‖p.2.1‖ : ℂ) * (-p.2.1) =
        (‖p.2.1‖ : ℂ) * Complex.I * p.2.1 := by
      calc (‖p.2.1‖ : ℂ) * (-p.2.1)
          = (‖p.2.1‖ : ℂ) * p.2.2 := by rw [hVW]
        _ = (‖p.2.2‖ : ℂ) * Complex.I * p.2.1 := heq
        _ = (‖p.2.1‖ : ℂ) * Complex.I * p.2.1 := by rw [hnorm]
    linear_combination -h2
  have h2 : ((‖p.2.1‖ : ℂ) * p.2.1) * (1 + Complex.I) = 0 := by
    linear_combination h1
  have hne : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h3 : (‖p.2.1‖ : ℂ) * p.2.1 = 0 :=
    (mul_eq_zero.mp h2).resolve_right hne
  have hVne : (‖p.2.1‖ : ℂ) ≠ 0 := by exact_mod_cast hVpos.ne'
  have : p.2.1 = 0 := (mul_eq_zero.mp h3).resolve_left hVne
  simp [this] at hVpos

/-! ## Prescribed-direction hypotheses (literature input,
not theorems of this repo) -/

/-- **Fung-type prescribed diagonal direction, as a hypothesis.**
For every direction `u` there is a configuration in
`FlatConfig γ d` whose `flatDir` is `u`.  This is the form in
which a prescribed-diagonal-direction rhombus theorem would
enter; it is *assumed*, not proved, here.  Special-corner
exceptions in some formulations would weaken this to all but
finitely many `u`, which is strictly less. -/
def PrescribedFlatDirection (γ : Circle → ℂ) (d : ℝ) : Prop :=
  ∀ u : Circle, ∃ p ∈ FlatConfig γ d, flatDir p = (u : ℂ)

/-- `flatDir` as a map to the circle, at positive floor. -/
def flatDirCircle {d : ℝ} (hd : 0 < d) :
    ↥(FlatConfig γ d) → Circle :=
  fun p => ⟨flatDir p.1,
    mem_sphere_zero_iff_norm.mpr (norm_flatDir hd p.2)⟩

/-- Fung-type existence is exactly direction surjectivity on
`FlatConfig γ d` — no loop, branch, or parity content. -/
theorem prescribedFlatDirection_iff_surjective {d : ℝ} (hd : 0 < d) :
    PrescribedFlatDirection γ d ↔
      Function.Surjective (flatDirCircle (γ := γ) hd) := by
  constructor
  · intro h u
    obtain ⟨p, hp, hdir⟩ := h u
    exact ⟨⟨p, hp⟩, Subtype.ext hdir⟩
  · intro h u
    obtain ⟨⟨p, hp⟩, hdir⟩ := h u
    exact ⟨p, hp, congrArg Subtype.val hdir⟩

/-- **Nielsen-type prescribed side direction, as a hypothesis.**
For every direction `u` there is a configuration in
`FlatConfig γ d` with a side vector parallel to `u`.  Assumed,
not proved, here.  By `sideVecMinus_identity` /
`sideVecPlus_identity` this does not prescribe `flatDir`: the
side direction differs from `flatDir` by the unknown angle
`∓arctan(‖W‖/‖V‖)`. -/
def NielsenSideDirection (γ : Circle → ℂ) (d : ℝ) : Prop :=
  ∀ u : Circle, ∃ p ∈ FlatConfig γ d,
    (∃ t : ℝ, sideVecMinus p = (t : ℂ) * (u : ℂ)) ∨
    (∃ t : ℝ, sideVecPlus p = (t : ℂ) * (u : ℂ))

/-- In the Nielsen hypothesis the scalar is automatically
nonzero at positive floor, since side vectors do not vanish. -/
theorem nielsenSideDirection_scalar_ne_zero {d : ℝ} (hd : 0 < d)
    (h : NielsenSideDirection γ d) (u : Circle) :
    ∃ p ∈ FlatConfig γ d,
      (∃ t : ℝ, t ≠ 0 ∧ sideVecMinus p = (t : ℂ) * (u : ℂ)) ∨
      (∃ t : ℝ, t ≠ 0 ∧ sideVecPlus p = (t : ℂ) * (u : ℂ)) := by
  obtain ⟨p, hp, hside⟩ := h u
  refine ⟨p, hp, ?_⟩
  rcases hside with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    refine ⟨t, ?_, ht⟩
    intro ht0
    apply sideVecMinus_ne_zero hd hp
    rw [ht, ht0]
    simp
  · right
    refine ⟨t, ?_, ht⟩
    intro ht0
    apply sideVecPlus_ne_zero hd hp
    rw [ht, ht0]
    simp

/-! ## Direction-parametrized branches: the exact extra input -/

/-- A finite family of direction-parametrized branches in
`FlatConfig γ d`: continuous selections `branch i` over the
direction circle with `flatDir (branch i u) = c i * u` (phase
offset `c i` allows either diagonal labelling), permuted up to
homotopy by the quarter-turn, with an odd number of branches.

This is the Emch branch-parity input in direction-parametrized
form.  Nielsen/Fung existence provides none of its parts: no
continuous branches, no finiteness, no `step`-permutation, and
no oddness. -/
structure DirectionBranchFamily (γ : Circle → ℂ) {d : ℝ}
    (hd : 0 < d) where
  ι : Type
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  branch : ι → Circle → ↥(FlatConfig γ d)
  phase : ι → Circle
  continuous_branch : ∀ i, Continuous (branch i)
  flatDir_branch : ∀ i u,
    flatDir (branch i u).1 = ((phase i * u : Circle) : ℂ)
  perm : Equiv.Perm ι
  homotopic_step : ∀ i,
    LoopHomotopic (stepLoop (branch i)) (branch (perm i))
  odd_card : Odd (Fintype.card ι)

/-- Direction-parametrized branches with odd count and
`step`-permutation give `H_cyc`: every branch direction loop
is a constant rotation of the identity, hence odd winding,
and the odd count is the total parity. -/
theorem hcyc_of_directionBranchFamily {d : ℝ} (hd : 0 < d)
    (B : DirectionBranchFamily γ hd) : HCyc γ hd := by
  letI := B.fintype
  letI := B.decidableEq
  refine ⟨B.ι, B.fintype, B.decidableEq, B.branch, B.perm,
    B.continuous_branch, B.homotopic_step, Finset.univ, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_univ, true_iff]
    have hdir : dirLoop hd (B.branch i) =
        fun u => B.phase i * u := by
      funext u
      apply Subtype.ext
      show flatDir (B.branch i u).1 =
        ((B.phase i * u : Circle) : ℂ)
      exact B.flatDir_branch i u
    rw [hdir, oddWinding_const_mul_iff]
    exact oddWinding_id
  · rw [Finset.card_univ]
    exact B.odd_card

/-- Hence a direction branch family forces a centered square.
Conditional: constructing the family is the open input. -/
theorem square_of_directionBranchFamily {d : ℝ} (hd : 0 < d)
    (B : DirectionBranchFamily γ hd) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) :=
  square_of_hcyc hd (hcyc_of_directionBranchFamily hd B)

/-! ## Single continuous selection -/

/-- Rotating the domain of a loop by the quarter-turn is
homotopic to the loop, through rotations. -/
theorem loopHomotopic_rotate_quarter {d : ℝ}
    {s : Circle → ↥(FlatConfig γ d)} (hs : Continuous s) :
    LoopHomotopic (fun z => s (Countermodel.iCircle * z)) s := by
  refine ⟨fun p =>
    s (Circle.exp ((1 - (p.1 : ℝ)) * (Real.pi / 2)) * p.2), ?_, ?_, ?_⟩
  · apply hs.comp
    exact (Circle.exp.continuous.comp
      (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const))).mul continuous_snd
  · intro z
    have hexp : Circle.exp ((1 - ((0 : I) : ℝ)) * (Real.pi / 2)) =
        Countermodel.iCircle := by
      apply Subtype.ext
      simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
    show s (Circle.exp ((1 - ((0 : I) : ℝ)) * (Real.pi / 2)) * z) =
      s (Countermodel.iCircle * z)
    rw [hexp]
  · intro z
    have hexp : Circle.exp ((1 - ((1 : I) : ℝ)) * (Real.pi / 2)) = 1 := by
      simp
    show s (Circle.exp ((1 - ((1 : I) : ℝ)) * (Real.pi / 2)) * z) = s z
    rw [hexp, one_mul]

/-- Homotopy of loops through `FlatConfig` is transitive
(concatenation in the homotopy parameter). -/
theorem loopHomotopic_trans {d : ℝ}
    {l m n : Circle → ↥(FlatConfig γ d)}
    (h₁ : LoopHomotopic l m) (h₂ : LoopHomotopic m n) :
    LoopHomotopic l n := by
  obtain ⟨H₁, hH₁, h₁0, h₁1⟩ := h₁
  obtain ⟨H₂, hH₂, h₂0, h₂1⟩ := h₂
  -- Reparametrize: first half `H₁`, second half `H₂`.
  let φ : I → I := fun t => ⟨min (2 * (t : ℝ)) 1, by
    constructor
    · exact le_min (mul_nonneg (by norm_num) t.2.1) (by norm_num)
    · exact min_le_right _ _⟩
  let ψ : I → I := fun t => ⟨max (2 * (t : ℝ) - 1) 0, by
    constructor
    · exact le_max_right _ _
    · apply max_le
      · have ht := t.2.2
        linarith
      · norm_num⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).min continuous_const
  have hψ : Continuous ψ := by
    apply Continuous.subtype_mk
    exact ((continuous_const.mul continuous_subtype_val).sub
      continuous_const).max continuous_const
  refine ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2
      then H₁ (φ p.1, p.2) else H₂ (ψ p.1, p.2), ?_, ?_, ?_⟩
  · apply Continuous.if_le
    · exact hH₁.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
    · exact hH₂.comp ((hψ.comp continuous_fst).prodMk continuous_snd)
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_const
    · intro p hp
      have hφp : φ p.1 = 1 := by
        apply Subtype.ext
        show min (2 * (p.1 : ℝ)) 1 = 1
        rw [hp]
        norm_num
      have hψp : ψ p.1 = 0 := by
        apply Subtype.ext
        show max (2 * (p.1 : ℝ) - 1) 0 = 0
        rw [hp]
        norm_num
      rw [hφp, hψp, h₁1, h₂0]
  · intro z
    have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    show (if ((0 : I) : ℝ) ≤ 1 / 2 then H₁ (φ 0, z)
      else H₂ (ψ 0, z)) = l z
    rw [if_pos hle]
    have hφ0 : φ 0 = 0 := by
      apply Subtype.ext
      show min (2 * ((0 : I) : ℝ)) 1 = 0
      norm_num
    rw [hφ0, h₁0]
  · intro z
    have hnle : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    show (if ((1 : I) : ℝ) ≤ 1 / 2 then H₁ (φ 1, z)
      else H₂ (ψ 1, z)) = n z
    rw [if_neg hnle]
    have hψ1 : ψ 1 = 1 := by
      apply Subtype.ext
      show max (2 * ((1 : I) : ℝ) - 1) 0 = 1
      norm_num
    rw [hψ1, h₂1]

/-- A continuous Fung-type selection over the direction circle,
plus the fiber-homotopy input identifying `step (s z)` with
`s (i * z)` up to homotopy through `FlatConfig` (both lie over
direction `i * z`), gives `H_cyc` with a single loop.

The selection and the fiber homotopy are exactly what
prescribed-direction existence does not provide. -/
theorem hcyc_of_selection_fiber_homotopy {d : ℝ} (hd : 0 < d)
    {s : Circle → ↥(FlatConfig γ d)} (hs : Continuous s)
    (hdir : ∀ u, flatDir (s u).1 = (u : ℂ))
    (hfiber : LoopHomotopic (stepLoop s)
      (fun z => s (Countermodel.iCircle * z))) :
    HCyc γ hd := by
  have hdirLoop : dirLoop hd s = fun z : Circle => z := by
    funext z
    apply Subtype.ext
    show flatDir (s z).1 = (z : ℂ)
    exact hdir z
  refine ⟨Unit, inferInstance, inferInstance, fun _ => s, 1,
    fun _ => hs, ?_, {()}, ?_, by simp⟩
  · intro _
    exact loopHomotopic_trans hfiber (loopHomotopic_rotate_quarter hs)
  · intro i
    cases i
    simp only [Finset.mem_singleton]
    constructor
    · intro _
      rw [hdirLoop]
      exact oddWinding_id
    · intro _
      trivial

/-- Pointwise `τ`-compatible selection: `step (s u) = s (i * u)`.
This implies the fiber homotopy, hence `H_cyc`. -/
theorem hcyc_of_selection_step_compatible {d : ℝ} (hd : 0 < d)
    {s : Circle → ↥(FlatConfig γ d)} (hs : Continuous s)
    (hdir : ∀ u, flatDir (s u).1 = (u : ℂ))
    (hstep : ∀ u, stepLoop s u = s (Countermodel.iCircle * u)) :
    HCyc γ hd :=
  hcyc_of_selection_fiber_homotopy hd hs hdir
    ⟨fun p => stepLoop s p.2, by
      exact (continuous_stepLoop hs).comp continuous_snd,
     fun z => rfl, fun z => hstep z⟩

/-- `τ`-compatibility forces the imbalance to flip sign over a
quarter turn of the direction parameter.  Hence such a
selection is already square-strength: imbalance vanishes
somewhere on the quarter arc, or a square is already present.
Nielsen/Fung existence gives no such selection. -/
theorem imbalance_selection_quarter_turn {d : ℝ}
    {s : Circle → ↥(FlatConfig γ d)}
    (hstep : ∀ u, stepLoop s u = s (Countermodel.iCircle * u))
    (u : Circle) :
    imbalance (s (Countermodel.iCircle * u)).1 =
      -imbalance (s u).1 := by
  have h := congrArg (fun p : ↥(FlatConfig γ d) => imbalance p.1)
    (hstep u)
  simp only [] at h
  rw [show imbalance (stepLoop s u).1 = -imbalance (s u).1 from
    imbalance_step _] at h
  exact h.symm

/-- A continuous selection with fiber homotopy forces a
centered square.  Conditional: selection + fiber homotopy are
the open inputs. -/
theorem square_of_selection_fiber_homotopy {d : ℝ} (hd : 0 < d)
    {s : Circle → ↥(FlatConfig γ d)} (hs : Continuous s)
    (hdir : ∀ u, flatDir (s u).1 = (u : ℂ))
    (hfiber : LoopHomotopic (stepLoop s)
      (fun z => s (Countermodel.iCircle * z))) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) :=
  square_of_hcyc hd
    (hcyc_of_selection_fiber_homotopy hd hs hdir hfiber)

end SquarePeg.PrescribedDirection
end
