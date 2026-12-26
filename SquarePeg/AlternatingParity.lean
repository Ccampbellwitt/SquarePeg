import SquarePeg.EndpointOrder
import SquarePeg.DegreeComponent
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Parity/degree infrastructure in the alternating locus

This module attacks the parity/degree step for route (2): a
connected family in `Config γ c` meeting both imbalance signs.
Coarse endpoint order alone does not connect the sign classes
(`EndpointOrder.order_sign_partition_of_no_square`), and the
abstract two-circle model (two circles exchanged by the
quarter-turn, each mapping with degree one to the direction
circle, imbalance `±1`, decorated with the alternating label)
shows that direction degree, direction surjectivity, and coarse
order type together still do not exclude the sign partition.

What is proved here is the exact conditional infrastructure such
an argument would have to feed, together with formal kills of
the insufficient candidates:

* the alternating locus, its invariance under the quarter-turn
  `step`, and the curve-seeing maps on it (diagonal direction and
  the four endpoint parameters, cycled by `step`);
* `step` maps connected components of the alternating locus to
  connected components, so under square exclusion components
  occur in `step`-orbits of size `2` or `4`
  (`component_step_ne_of_no_square`);
* **branch parity** (`square_of_odd_branch_family`): a finite
  family of pairwise disjoint nonempty connected subsets of the
  alternating locus, permuted by `step`, with an odd number of
  branches, contains a square.  This is the Emch-type statement:
  the permutation induced by `step` has order dividing `4`, so
  an odd branch count forces a `step`-invariant branch, and a
  connected invariant branch contains a point and its step.
  Consequently a finite branch decomposition under square
  exclusion has an even number of branches
  (`even_card_of_branch_family_of_no_square`);
* **additive index** (`square_of_additive_index`): an additive
  index on clopen subsets of the alternating locus, nonzero in
  total and vanishing on clopen pieces lying in either strict
  sign class, forces a square, via
  `LocalDegree.hits_all_closed`.  The hypothesis is exactly an
  index concentrated at imbalance zero; constructing one from
  Jordan geometry (e.g. a local degree of an endpoint-parameter
  map) is the open input, and the countermodel below shows it
  cannot come from direction/order/sign data alone;
* **fiber parity is false as stated**
  (`even_card_direction_fiber`): every finite fiber of
  `diagDir ^ 4` (equivalently, of the diagonal direction modulo
  quarter-turns) on `Config γ c` has *even* cardinality,
  unconditionally, because `step ^ 2` preserves the fiber and
  acts fixed-point-freely.  So "odd direction fiber" can never
  be the Emch input at the level of ordered configurations; the
  parity must be counted on branches/components, where
  `step ^ 2`-identification has already been made;
* the abstract two-circle countermodel, formalized
  (`Countermodel`), satisfying continuity, `step ^ 4 = id`,
  imbalance negation with no zero, direction equivariance with
  each sign class mapping homeomorphically to the direction
  circle, even branch count, and vanishing of every additive
  index that vanishes on the sign classes.  Hence none of those
  properties, alone or together, implies a square; a successful
  parity argument must use finer Jordan input (endpoint
  parameters, center position, transversality/regularity, or
  realization of the Dec 19–20 conditional hypotheses).

Nothing here closes C4 or ROOT: the odd branch count and the
additive index are hypotheses, not theorems about an arbitrary
continuous Jordan curve.  For merely continuous curves both can
fail by degeneration (branches escaping to scale `c → 0`, ratio
`→ 0` or `∞`, or into the folded/colliding boundary when the
floor is dropped), which is exactly where Emch-type parity
uses regularity.
-/

noncomputable section
namespace SquarePeg.AlternatingParity

open Set SquarePeg.CenteredComponent SquarePeg.EndpointOrder

variable {γ : Circle → ℂ}

/-- The alternating locus at floor `c`: centered perpendicular
configurations whose endpoint parameters are interleaved. -/
def AlternatingLocus (hγ : Continuous γ) (hin : Function.Injective γ)
    (c : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {p ∈ Config γ c | Alternating hγ hin p}

theorem alternatingLocus_subset_config (hγ : Continuous γ)
    (hin : Function.Injective γ) (c : ℝ) :
    AlternatingLocus hγ hin c ⊆ Config γ c :=
  fun _ hp => hp.1

/-- The quarter-turn is continuous (it is a coordinate
permutation with a sign). -/
theorem continuous_step : Continuous step := by
  unfold step
  exact continuous_fst.prodMk
    ((continuous_snd.comp continuous_snd).prodMk
      ((continuous_fst.comp continuous_snd).neg))

theorem step_step (p : ℂ × ℂ × ℂ) :
    step (step p) = (p.1, -p.2.1, -p.2.2) := rfl

theorem step_step_step_step (p : ℂ × ℂ × ℂ) :
    step (step (step (step p))) = p := by
  obtain ⟨Z, V, W⟩ := p
  simp [step]

theorem step_iterate_four (p : ℂ × ℂ × ℂ) : step^[4] p = p := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    Function.id_def]
  exact step_step_step_step p

/-- `step ^ 2` has no fixed point at a positive floor: it negates
both half-diagonals, which are nonzero there.  This is what makes
direction-fiber parity even (see `even_card_direction_fiber`). -/
theorem step_step_ne {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Config γ c) : step (step p) ≠ p := by
  intro h
  have hV : p.2.1 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hc hp.1)
  have := congrArg (fun q : ℂ × ℂ × ℂ => q.2.1) h
  simp only [step_step] at this
  exact hV (by linear_combination -this / 2)

/-- The alternating locus is invariant under the quarter-turn. -/
theorem step_mem_alternatingLocus (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ AlternatingLocus hγ hin c) :
    step p ∈ AlternatingLocus hγ hin c :=
  ⟨step_mem_config hp.1, (alternating_step_iff hγ hin hc hp.1).mpr hp.2⟩

theorem step_image_alternatingLocus (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c) :
    step '' AlternatingLocus hγ hin c = AlternatingLocus hγ hin c := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact step_mem_alternatingLocus hγ hin hc hp
  · intro p hp
    refine ⟨step (step (step p)), ?_, ?_⟩
    · exact step_mem_alternatingLocus hγ hin hc
        (step_mem_alternatingLocus hγ hin hc
          (step_mem_alternatingLocus hγ hin hc hp))
    · exact step_step_step_step p

/-- The alternating locus is compact: it is a clopen subset of
the compact configuration space. -/
theorem isCompact_alternatingLocus (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c) :
    IsCompact (AlternatingLocus hγ hin c) := by
  haveI : CompactSpace ↥(Config γ c) :=
    isCompact_iff_compactSpace.mp (isCompact_config hγ hc)
  have hclosed : IsClosed {p : ↥(Config γ c) | Alternating hγ hin p.1} :=
    (isClopen_alternating hγ hin hc).isClosed
  have heq : AlternatingLocus hγ hin c =
      Subtype.val '' {p : ↥(Config γ c) | Alternating hγ hin p.1} := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨p, hp.1⟩, hp.2, rfl⟩
    · rintro ⟨⟨p, hp⟩, halt, rfl⟩
      exact ⟨hp, halt⟩
  rw [heq]
  exact (hclosed.isCompact).image continuous_subtype_val

/-! ## Curve-seeing maps: diagonal direction and endpoint parameters -/

/-- Direction of the first diagonal, as a unit complex number
(on `Config γ c`; extended by the same formula everywhere). -/
def diagDir (p : ℂ × ℂ × ℂ) : ℂ := (‖p.2.1‖ : ℂ)⁻¹ * p.2.1

theorem norm_diagDir {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Config γ c) : ‖diagDir p‖ = 1 := by
  have hV : 0 < ‖p.2.1‖ := lt_of_lt_of_le hc hp.1
  simp [diagDir, abs_of_pos hV, hV.ne']

theorem continuousOn_diagDir {c : ℝ} (hc : 0 < c) :
    ContinuousOn diagDir (Config γ c) := by
  unfold diagDir
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((continuous_fst.comp continuous_snd).norm.continuousOn)
    · intro p hp
      have hV : 0 < ‖p.2.1‖ := lt_of_lt_of_le hc hp.1
      exact_mod_cast hV.ne'
  · exact (continuous_fst.comp continuous_snd).continuousOn

/-- The quarter-turn rotates the diagonal direction by `i`:
direction equivariance, which the countermodel also satisfies. -/
theorem diagDir_step {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Config γ c) : diagDir (step p) = Complex.I * diagDir p := by
  obtain ⟨hV, hW, ⟨r, hr, hWr⟩, -⟩ := hp
  have hVpos : 0 < ‖p.2.1‖ := lt_of_lt_of_le hc hV
  have hnorm : ‖p.2.2‖ = r * ‖p.2.1‖ := by
    rw [hWr]
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_one]
  show diagDir (p.1, p.2.2, -p.2.1) = Complex.I * diagDir p
  unfold diagDir
  simp only
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnC : (‖p.2.1‖ : ℂ) ≠ 0 := by exact_mod_cast hVpos.ne'
  have hVne : p.2.1 ≠ 0 := norm_pos_iff.mp hVpos
  rw [hnorm, hWr]
  push_cast
  field_simp
  ring

/-- Endpoint parameters of a configuration, in the order
`(a, a', b, b')` for endpoints `Z+V, Z-V, Z+W, Z-W`.  These see
the curve itself, unlike the diagonal direction. -/
def endpointParams (hγ : Continuous γ) (hin : Function.Injective γ)
    (p : ℂ × ℂ × ℂ) : Circle × Circle × Circle × Circle :=
  (param hγ hin (p.1 + p.2.1), param hγ hin (p.1 - p.2.1),
    param hγ hin (p.1 + p.2.2), param hγ hin (p.1 - p.2.2))

/-- The quarter-turn cycles the endpoint parameters:
`(a, a', b, b') ↦ (b, b', a', a)`. -/
theorem endpointParams_step (hγ : Continuous γ)
    (hin : Function.Injective γ) (p : ℂ × ℂ × ℂ) :
    endpointParams hγ hin (step p) =
      ((endpointParams hγ hin p).2.2.1, (endpointParams hγ hin p).2.2.2,
        (endpointParams hγ hin p).2.1, (endpointParams hγ hin p).1) := by
  unfold endpointParams step
  simp only [sub_eq_add_neg, sub_neg_eq_add, neg_neg]

/-! ## Components of the alternating locus -/

theorem step_iterate_image_alternatingLocus (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    step^[k] '' AlternatingLocus hγ hin c = AlternatingLocus hγ hin c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', image_comp, ih]
    exact step_image_alternatingLocus hγ hin hc

/-- The quarter-turn maps the component of `p` in the alternating
locus onto the component of `step p`. -/
theorem step_image_connectedComponentIn (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ AlternatingLocus hγ hin c) :
    step '' connectedComponentIn (AlternatingLocus hγ hin c) p =
      connectedComponentIn (AlternatingLocus hγ hin c) (step p) := by
  apply Subset.antisymm
  · have h := continuous_step.image_connectedComponentIn_subset hp
    rwa [step_image_alternatingLocus hγ hin hc] at h
  · intro q hq
    have h3 : step^[3] ''
        connectedComponentIn (AlternatingLocus hγ hin c) (step p) ⊆
        connectedComponentIn (AlternatingLocus hγ hin c) p := by
      have h := (continuous_step.iterate 3).image_connectedComponentIn_subset
        (step_mem_alternatingLocus hγ hin hc hp)
      rw [step_iterate_image_alternatingLocus hγ hin hc 3] at h
      have h3p : step^[3] (step p) = p := by
        simp only [Function.iterate_succ, Function.iterate_zero,
          Function.comp_apply, Function.id_def]
        exact step_step_step_step p
      rwa [h3p] at h
    refine ⟨step^[3] q, h3 (mem_image_of_mem _ hq), ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, Function.id_def]
    exact step_step_step_step q

/-- Under square exclusion, no component of the alternating locus
is mapped to itself by the quarter-turn: such a component would
contain a point and its step, hence a square.  Components
therefore occur in `step`-orbits of size `2` or `4`; in
particular any finite branch decomposition has even cardinality
(`even_card_of_branch_family_of_no_square`). -/
theorem component_step_ne_of_no_square (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ))
    {p : ℂ × ℂ × ℂ} (hp : p ∈ AlternatingLocus hγ hin c) :
    step '' connectedComponentIn (AlternatingLocus hγ hin c) p ≠
      connectedComponentIn (AlternatingLocus hγ hin c) p := by
  intro h
  apply miss
  have hconn : IsConnected
      (connectedComponentIn (AlternatingLocus hγ hin c) p) :=
    ⟨⟨p, mem_connectedComponentIn hp⟩,
      isPreconnected_connectedComponentIn⟩
  have hsub : connectedComponentIn (AlternatingLocus hγ hin c) p ⊆
      Config γ c :=
    (connectedComponentIn_subset _ _).trans
      (alternatingLocus_subset_config hγ hin c)
  have hstep : step p ∈
      connectedComponentIn (AlternatingLocus hγ hin c) p := by
    rw [← h]
    exact mem_image_of_mem step (mem_connectedComponentIn hp)
  exact square_of_step_mem_connected hc hconn hsub
    (mem_connectedComponentIn hp) hstep

/-! ## Branch parity: the Emch-type conditional -/

/-- **Branch parity.**  A finite family of pairwise disjoint
nonempty connected subsets of the alternating locus, permuted by
the quarter-turn, with an odd number of branches, contains a
square.

This is the precise form an Emch-type parity argument would
have to supply for a continuous Jordan curve: branches of
alternating centered rhombi at a fixed positive floor, finitely
many, covering the relevant locus, with odd count.  The proof is
pure permutation parity: the branch permutation has order
dividing `4` (since `step ^ 4 = id` and branches are disjoint),
so an odd count forces a fixed branch, which is a connected
`step`-invariant family and therefore contains a square.  The
hypotheses are not known for arbitrary continuous curves:
branches can escape to scale `c → 0` or ratio `→ 0, ∞`, and at
a fixed floor the alternating locus may have infinitely many
components. -/
theorem square_of_odd_branch_family (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Set (ℂ × ℂ × ℂ)}
    (hconn : ∀ i, IsConnected (S i))
    (hsub : ∀ i, S i ⊆ AlternatingLocus hγ hin c)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {σ : Equiv.Perm ι} (hstep : ∀ i, step '' S i = S (σ i))
    (hodd : Odd (Fintype.card ι)) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  have hiter : ∀ (k : ℕ) (i : ι), step^[k] '' S i = S (σ^[k] i) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [Function.iterate_succ', image_comp, ih, hstep,
        Function.iterate_succ_apply']
  have hσ4 : σ ^ 4 = 1 := by
    apply DFunLike.ext
    intro i
    have hSi : S i = S (σ^[4] i) := by
      rw [← hiter 4 i]
      ext q
      constructor
      · intro hq
        exact ⟨q, hq, step_iterate_four q⟩
      · rintro ⟨q, hq, rfl⟩
        rwa [step_iterate_four]
    have hfix4 : σ^[4] i = i := by
      by_cases h : σ^[4] i = i
      · exact h
      · exfalso
        obtain ⟨p, hp⟩ := (hconn i).nonempty
        have hp' : p ∈ S (σ^[4] i) := hSi ▸ hp
        exact disjoint_left.mp (hdisj (σ^[4] i) i h) hp' hp
    simpa [Equiv.Perm.coe_pow] using hfix4
  obtain ⟨i, hi⟩ := Equiv.Perm.exists_fixed_point_of_prime
    (p := 2) (n := 2) (by
      intro hdvd
      exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd))
      (by simpa using hσ4)
  obtain ⟨p, hp⟩ := (hconn i).nonempty
  have hstep_mem : step p ∈ S i := by
    have : step p ∈ S (σ i) := by
      rw [← hstep i]
      exact mem_image_of_mem step hp
    rwa [hi] at this
  exact square_of_step_mem_connected hc (hconn i)
    ((hsub i).trans (alternatingLocus_subset_config hγ hin c)) hp hstep_mem

/-- Contrapositive form: under square exclusion, a finite branch
decomposition of (part of) the alternating locus permuted by the
quarter-turn has an even number of branches.  Odd branch parity
is therefore exactly the missing Emch input, not a consequence
of the configuration-space formalism. -/
theorem even_card_of_branch_family_of_no_square (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Set (ℂ × ℂ × ℂ)}
    (hconn : ∀ i, IsConnected (S i))
    (hsub : ∀ i, S i ⊆ AlternatingLocus hγ hin c)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {σ : Equiv.Perm ι} (hstep : ∀ i, step '' S i = S (σ i)) :
    Even (Fintype.card ι) := by
  rcases Nat.even_or_odd (Fintype.card ι) with h | h
  · exact h
  · exact absurd (square_of_odd_branch_family hγ hin hc hconn hsub
      hdisj hstep h) miss

/-! ## Direction-fiber parity is even, unconditionally -/

/-- A fixed-point-free involution on a finite type forces even
cardinality. -/
theorem even_card_of_involution_fixedPointFree {α : Type*}
    [Fintype α] [DecidableEq α] {f : α → α}
    (hf : ∀ x, f (f x) = x) (hfix : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2)
    (n := 1) (by
      funext x
      exact hf x)
  have hempty : IsEmpty f.fixedPoints :=
    ⟨fun x => hfix x.1 x.2⟩
  rw [Fintype.card_eq_zero_iff.mpr hempty] at hmod
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp hmod)

/-- **Direction-fiber parity kill.**  Every finite fiber of
`diagDir ^ 4` on `Config γ c` — the diagonal direction modulo
quarter-turns — has even cardinality, with no square-exclusion
hypothesis.  Indeed `step ^ 2` preserves the fiber and acts
fixed-point-freely at a positive floor.  So an "odd direction
fiber" statement for ordered configurations is false as stated
and can never serve as the Emch input; parity must be counted
after the `step ^ 2` identification, i.e. on branches or
components. -/
theorem even_card_direction_fiber {c : ℝ} (hc : 0 < c) (w : ℂ)
    [Fintype {p // p ∈ Config γ c ∧ diagDir p ^ 4 = w}] :
    Even (Fintype.card {p // p ∈ Config γ c ∧ diagDir p ^ 4 = w}) := by
  classical
  let f : {p // p ∈ Config γ c ∧ diagDir p ^ 4 = w} →
      {p // p ∈ Config γ c ∧ diagDir p ^ 4 = w} :=
    fun p => ⟨step (step p.1), step_mem_config (step_mem_config p.2.1), by
      have h1 := diagDir_step hc p.2.1
      have h2 := diagDir_step hc (step_mem_config p.2.1)
      rw [h2, h1]
      have hII : Complex.I * (Complex.I * diagDir p.1) =
          -diagDir p.1 := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      have : (Complex.I * (Complex.I * diagDir p.1)) ^ 4 =
          diagDir p.1 ^ 4 := by
        rw [hII]
        ring
      rw [this]
      exact p.2.2⟩
  apply even_card_of_involution_fixedPointFree (f := f)
  · intro p
    apply Subtype.ext
    show step (step (step (step p.1))) = p.1
    exact step_step_step_step p.1
  · intro p hp
    apply step_step_ne hc p.2.1
    have := congrArg Subtype.val hp
    exact this

/-! ## Additive index on the alternating locus -/

/-- **Additive-index conditional.**  If the alternating locus at
a positive floor carries an additive index `d` on its clopen
subsets, nonzero in total and vanishing on every clopen piece
lying in either strict imbalance sign class, then a square
exists.

The index is exactly a local degree concentrated at imbalance
zero.  No such index is constructed here or elsewhere in the
repo for an arbitrary continuous Jordan curve; the countermodel
below shows it cannot be built from direction, coarse order, and
sign data alone.  A construction would have to see the curve,
e.g. through endpoint parameters or center position, with
degeneration escapes (`c → 0`, ratio `→ 0, ∞`, folded boundary)
controlled. -/
theorem square_of_additive_index (hγ : Continuous γ)
    (hin : Function.Injective γ) {c : ℝ} (hc : 0 < c)
    (d : Set ↥(AlternatingLocus hγ hin c) → ℤ)
    (h0 : d ∅ = 0) (ht : d univ ≠ 0)
    (hadd : ∀ V W : Set ↥(AlternatingLocus hγ hin c),
      IsClopen V → IsClopen W → Disjoint V W →
      d (V ∪ W) = d V + d W)
    (hpos : ∀ V : Set ↥(AlternatingLocus hγ hin c), IsClopen V →
      V ⊆ {x | 0 < imbalance x.1} → d V = 0)
    (hneg : ∀ V : Set ↥(AlternatingLocus hγ hin c), IsClopen V →
      V ⊆ {x | imbalance x.1 < 0} → d V = 0) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  haveI : CompactSpace ↥(AlternatingLocus hγ hin c) :=
    isCompact_iff_compactSpace.mp
      (isCompact_alternatingLocus hγ hin hc)
  obtain ⟨x, hx⟩ := SquarePeg.LocalDegree.hits_all_closed d h0 ht hadd
  have hcont : Continuous (fun x : ↥(AlternatingLocus hγ hin c) =>
      imbalance x.1) :=
    continuous_imbalance.comp continuous_subtype_val
  obtain ⟨a, ha_comp, ha_nonneg⟩ := hx {x | 0 ≤ imbalance x.1}
    (isClosed_le continuous_const hcont) (fun V hV hdisj =>
      hneg V hV (fun y hy => show imbalance y.1 < 0 from
        lt_of_not_ge (fun hy' => disjoint_left.mp hdisj hy hy')))
  obtain ⟨b, hb_comp, hb_nonpos⟩ := hx {x | imbalance x.1 ≤ 0}
    (isClosed_le hcont continuous_const) (fun V hV hdisj =>
      hpos V hV (fun y hy => show 0 < imbalance y.1 from
        lt_of_not_ge (fun hy' => disjoint_left.mp hdisj hy hy')))
  have hconn : IsConnected
      (Subtype.val '' connectedComponent x) :=
    isConnected_connectedComponent.image _
      continuous_subtype_val.continuousOn
  have hsub : Subtype.val '' connectedComponent x ⊆ Config γ c := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2.1
  have ha_mem : a.1 ∈ Subtype.val '' connectedComponent x :=
    mem_image_of_mem _ ha_comp
  have hb_mem : b.1 ∈ Subtype.val '' connectedComponent x :=
    mem_image_of_mem _ hb_comp
  have ha_nonneg' : 0 ≤ imbalance a.1 := ha_nonneg
  have hb_nonpos' : imbalance b.1 ≤ 0 := hb_nonpos
  rcases eq_or_lt_of_le ha_nonneg' with h | h
  · exact square_of_imbalance_eq_zero hc a.2.1 h.symm
  · rcases eq_or_lt_of_le hb_nonpos' with h' | h'
    · exact square_of_imbalance_eq_zero hc b.2.1 h'
    · exact square_of_sign_reversal hc hconn hsub ha_mem hb_mem h h'

/-! ## The abstract two-circle countermodel, formalized

Two circles exchanged by the quarter-turn, imbalance `±1`,
direction the circle coordinate.  This satisfies every formal
property used above — continuity, `τ ^ 4 = id`, imbalance
negation with no zero, direction equivariance with each sign
class mapping bijectively to the direction circle, even branch
count, and vanishing of every additive index that vanishes on
the sign classes — so none of those properties implies a
square.  A successful parity argument must therefore use input
this model lacks: endpoint parameters / center position
relative to the Jordan curve, regularity/transversality, or
realization of conditional geometric hypotheses. -/

namespace Countermodel

/-- The quarter-turn unit, as a point of `Circle`. -/
def iCircle : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

@[simp] theorem coe_iCircle : (iCircle : ℂ) = Complex.I := rfl

/-- Its inverse. -/
def negICircle : Circle :=
  ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

@[simp] theorem coe_negICircle : (negICircle : ℂ) = -Complex.I := rfl

/-- The quarter-turn on the countermodel: rotate the direction
by `i` and exchange the two circles. -/
def τ : Circle × Bool → Circle × Bool :=
  fun x => (iCircle * x.1, !x.2)

/-- Imbalance `±1`, by circle. -/
def δ : Circle × Bool → ℝ := fun x => if x.2 then 1 else -1

/-- Diagonal direction: the circle coordinate. -/
def dir : Circle × Bool → ℂ := fun x => (x.1 : ℂ)

theorem continuous_τ : Continuous τ := by
  unfold τ
  exact (continuous_const.mul continuous_fst).prodMk
    ((continuous_of_discreteTopology (f := fun b : Bool => !b)).comp
      continuous_snd)

theorem τ_iterate_four (x : Circle × Bool) : τ^[4] x = x := by
  obtain ⟨z, b⟩ := x
  cases b <;> refine Prod.ext ?_ rfl <;>
    simp only [τ, Function.iterate_succ, Function.comp_apply] <;>
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc] <;>
    convert one_mul z using 2 <;>
    apply Subtype.ext <;> simp [← mul_assoc]

theorem δ_τ (x : Circle × Bool) : δ (τ x) = -δ x := by
  obtain ⟨z, b⟩ := x
  cases b <;> simp [τ, δ]

theorem δ_ne_zero (x : Circle × Bool) : δ x ≠ 0 := by
  obtain ⟨z, b⟩ := x
  cases b <;> simp [δ]

theorem dir_τ (x : Circle × Bool) : dir (τ x) = Complex.I * dir x := by
  simp [τ, dir]

/-- Each sign class is a whole circle, hence connected, and the
direction map restricts to a bijection from it onto the unit
circle: direction degree one on each sign class, with no zero
of `δ`.  Direction degree therefore cannot exclude the sign
partition. -/
theorem sign_class_connected (b : Bool) :
    IsConnected (univ ×ˢ {b} : Set (Circle × Bool)) := by
  haveI : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace (f := Circle.exp)
      (fun z => ⟨_, Circle.exp_arg z⟩) Circle.exp.continuous
  exact isConnected_univ.prod isConnected_singleton

theorem sign_class_eq (b : Bool) :
    {x : Circle × Bool | (if b then 0 < δ x else δ x < 0)} =
      univ ×ˢ {b} := by
  ext ⟨z, b'⟩
  cases b <;> cases b' <;> simp [δ]

theorem dir_injective_range_on_sign_class (b : Bool) :
    Function.Injective (fun z : Circle => dir (z, b)) ∧
      Set.range (fun z : Circle => dir (z, b)) = {w : ℂ | ‖w‖ = 1} := by
  constructor
  · intro z w h
    exact Subtype.ext h
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      simp [dir, z.2]
    · intro hw
      exact ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, rfl⟩

/-- The two sign classes are the two branches, exchanged by
`τ`: branch count `2`, even, matching
`even_card_of_branch_family_of_no_square`.  Odd branch parity is
exactly what this model lacks. -/
theorem τ_image_sign_class (b : Bool) :
    τ '' (univ ×ˢ {b} : Set (Circle × Bool)) = univ ×ˢ {!b} := by
  ext ⟨z, b'⟩
  constructor
  · rintro ⟨⟨w, b''⟩, ⟨-, hb⟩, h⟩
    simp only [mem_singleton_iff] at hb
    have hb' : b' = !b := by
      have h2 := congrArg Prod.snd h
      simp only [τ] at h2
      rw [hb] at h2
      exact h2.symm
    simp [hb']
  · intro h
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and] at h
    refine ⟨(negICircle * z, b), ⟨mem_univ _, rfl⟩, ?_⟩
    refine Prod.ext ?_ h.symm
    apply Subtype.ext
    simp [τ, iCircle, negICircle, ← mul_assoc]

/-- Every additive index on clopen subsets of the countermodel
that vanishes on the two sign classes vanishes in total: the
hypothesis of `square_of_additive_index` cannot be supplied
from direction/order/sign data alone. -/
theorem additive_index_eq_zero (d : Set (Circle × Bool) → ℤ)
    (hadd : ∀ V W : Set (Circle × Bool), IsClopen V → IsClopen W →
      Disjoint V W → d (V ∪ W) = d V + d W)
    (hpos : d {x | 0 < δ x} = 0) (hneg : d {x | δ x < 0} = 0) :
    d univ = 0 := by
  have hclopen : ∀ b : Bool, IsClopen (univ ×ˢ {b} :
      Set (Circle × Bool)) :=
    fun b => isClopen_univ.prod (isClopen_discrete {b})
  have hunion : (univ : Set (Circle × Bool)) =
      {x | 0 < δ x} ∪ {x | δ x < 0} := by
    ext ⟨z, b⟩
    cases b <;> simp [δ]
  have hdisj : Disjoint {x : Circle × Bool | 0 < δ x}
      {x : Circle × Bool | δ x < 0} :=
    disjoint_left.mpr (fun _ h1 h2 => by
      simp only [mem_setOf_eq] at h1 h2
      linarith)
  have hpos' : IsClopen {x : Circle × Bool | 0 < δ x} := by
    have heq : {x : Circle × Bool | 0 < δ x} = univ ×ˢ {true} := by
      simpa using sign_class_eq true
    rw [heq]
    exact hclopen true
  have hneg' : IsClopen {x : Circle × Bool | δ x < 0} := by
    have heq : {x : Circle × Bool | δ x < 0} = univ ×ˢ {false} := by
      simpa using sign_class_eq false
    rw [heq]
    exact hclopen false
  rw [hunion, hadd _ _ hpos' hneg' hdisj, hpos, hneg, add_zero]

end Countermodel

end SquarePeg.AlternatingParity
end
