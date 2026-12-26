import SquarePeg.PrescribedDirectionCycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Nielsen's mountain-climbing structure: what connectedness
# would and would not give for `H_cyc`

`PrescribedDirectionCycle` measured the distance from
Nielsen/Fung existence-per-direction to `H_cyc`: selection,
`step`-permutation, and oddness are all missing.  This module
investigates the natural next hope — that Nielsen's
mountain-climbing *proof* supplies branch structure that the
theorem statement does not.

The proof (polygonal case; see the research note
`research/2026-12-23-c4-centered-component-dichotomy.md`,
seventh pass, for sources) fixes a line `L`, splits the curve
at its extreme points in the direction perpendicular to `L`
into two arcs, synchronizes equal-height points on the two
arcs by the polygonal mountain-climbing theorem, and then
varies the horizontal separation `d` of two synchronized pairs
to obtain a one-parameter family of parallelograms with a pair
of sides parallel to `L`, one of which is a rhombus.  The
connectedness in that argument is in the separation parameter
for *fixed* `L`, in parallelogram space — the intermediate
parallelograms are not perpendicular-diagonal configurations,
so the family does not lie in `FlatConfig γ d` except at the
rhombus point — and nothing in the argument is continuous in
`L`.  The general continuous case is by polygonal approximation
and a nondegeneration/diameter-floor estimate, which further
destroys any branch structure in `L`.

So the strongest branch-like conclusion one could hope to
extract is: all Nielsen rhombi, as `L` varies, lie in a single
connected subset `K ⊆ FlatConfig γ d` meeting every side
direction.  This module formalizes that hope as the labelled
hypothesis `ConnectedNielsenFamily` (not a theorem of this repo, and
not claimed to follow from Nielsen's proof) and proves:

1. **Connectedness alone cannot close route (2).**  Under
   square exclusion the imbalance sign is constant on any
   connected `K ⊆ FlatConfig γ d`
   (`imbalance_pos_iff_of_mem_connected`), so a connected
   Nielsen family lives in one sign class and cannot meet its
   quarter-turn image unless a square exists
   (`square_of_connected_step_mem`).  The abstract two-circle
   countermodel carries such a family with side-direction
   surjectivity, constant ratio decoration `r = 2` (hence ratio
   control), and constant positive imbalance
   (`countermodel_nielsen_family`): connectedness +
   side-surjectivity + alternating label + ratio control, as
   formal data, do not force a square or odd parity.

2. **The side-angle distortion does not hurt loop parity.**
   The normalized side direction is `flatDir` times a
   correction factor in the closed quarter arc
   `exp(-i·[0, π/2])` (`sideDirMinus_eq_flatDir_mul_correction`),
   and that correction has an explicit continuous square root
   on `FlatConfig γ d`.  Hence a loop in `FlatConfig γ d` has
   odd side-direction winding parity iff it has odd
   `flatDir` winding parity
   (`oddWinding_sideDirLoopMinus_iff`).  The unknown
   `arctan(‖W‖/‖V‖)` correction kills transfer of
   *surjectivity* from side direction to `flatDir`, but not
   transfer of *winding parity* along a loop.

3. **Exact extra input, side-direction form.**  Finitely many
   continuous branches over the oriented side-direction
   circle, `step`-permuted up to homotopy, with odd count
   (`SideBranchFamily`), give `H_cyc` and hence a square
   (`hcyc_of_sideBranchFamily`,
   `square_of_sideBranchFamily`).  Mountain climbing supplies
   none of the branches over `L`, the finiteness, the
   permutation, or the oddness.

4. **Literal `RP¹`-periodicity is the sharp extra strength.**
   A continuous selection over `RP¹` (side direction squaring
   to the parameter, branch switching allowed) forces a square
   (`square_of_nielsen_rp1_selection`), by a half-plane winding
   argument.  An oriented selection (period `2π`) exists in the
   countermodel; the difference is exactly the parity
   obstruction.  Nielsen gives existence per line, not a
   continuous section over `RP¹`.

C4/ROOT remain open.
-/

noncomputable section
namespace SquarePeg.NielsenFamily

open Set SquarePeg.CenteredComponent SquarePeg.AlternatingParity
  SquarePeg.FlatCycle SquarePeg.PrescribedDirection
open scoped unitInterval

variable {γ : Circle → ℂ}

/-! ## Normalized side directions and the correction factor -/

/-- Normalized first side direction `(V - W)/‖V - W‖`. -/
def sideDirMinus (p : ℂ × ℂ × ℂ) : ℂ :=
  (‖sideVecMinus p‖ : ℂ)⁻¹ * sideVecMinus p

/-- Normalized second side direction `(V + W)/‖V + W‖`. -/
def sideDirPlus (p : ℂ × ℂ × ℂ) : ℂ :=
  (‖sideVecPlus p‖ : ℂ)⁻¹ * sideVecPlus p

theorem norm_sideDirMinus {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    ‖sideDirMinus p‖ = 1 := by
  have hpos : 0 < ‖sideVecMinus p‖ :=
    norm_pos_iff.mpr (sideVecMinus_ne_zero hd hp)
  simp [sideDirMinus, abs_of_pos hpos, hpos.ne']

theorem norm_sideDirPlus {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    ‖sideDirPlus p‖ = 1 := by
  have hpos : 0 < ‖sideVecPlus p‖ :=
    norm_pos_iff.mpr (sideVecPlus_ne_zero hd hp)
  simp [sideDirPlus, abs_of_pos hpos, hpos.ne']

theorem continuous_sideVecMinus : Continuous sideVecMinus := by
  unfold sideVecMinus
  exact (continuous_fst.comp continuous_snd).sub
    (continuous_snd.comp continuous_snd)

theorem continuous_sideVecPlus : Continuous sideVecPlus := by
  unfold sideVecPlus
  exact (continuous_fst.comp continuous_snd).add
    (continuous_snd.comp continuous_snd)

theorem continuousOn_sideDirMinus {d : ℝ} (hd : 0 < d) :
    ContinuousOn sideDirMinus (FlatConfig γ d) := by
  unfold sideDirMinus
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · exact Complex.continuous_ofReal.comp_continuousOn
        continuous_sideVecMinus.norm.continuousOn
    · intro p hp
      have hpos : 0 < ‖sideVecMinus p‖ :=
        norm_pos_iff.mpr (sideVecMinus_ne_zero hd hp)
      exact_mod_cast hpos.ne'
  · exact continuous_sideVecMinus.continuousOn

theorem continuousOn_sideDirPlus {d : ℝ} (hd : 0 < d) :
    ContinuousOn sideDirPlus (FlatConfig γ d) := by
  unfold sideDirPlus
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · exact Complex.continuous_ofReal.comp_continuousOn
        continuous_sideVecPlus.norm.continuousOn
    · intro p hp
      have hpos : 0 < ‖sideVecPlus p‖ :=
        norm_pos_iff.mpr (sideVecPlus_ne_zero hd hp)
      exact_mod_cast hpos.ne'
  · exact continuous_sideVecPlus.continuousOn

/-- The angle correction between `flatDir` and the first side
direction, normalized: `(‖V‖ - i‖W‖)/‖‖V‖ - i‖W‖‖`, which is
`exp(-i·arctan(‖W‖/‖V‖))` where defined.  Its real part is
nonnegative, so it lies in the closed quarter arc from `1` to
`-i`; that is what makes it null-homotopic as a loop factor. -/
def correctionMinus (p : ℂ × ℂ × ℂ) : ℂ :=
  (‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ : ℂ)⁻¹ *
    ((‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ))

/-- The correction for the second side direction,
`exp(+i·arctan(‖W‖/‖V‖))` normalized. -/
def correctionPlus (p : ℂ × ℂ × ℂ) : ℂ :=
  (‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ : ℂ)⁻¹ *
    ((‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ))

theorem correctionMinus_ne_zero {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    (‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ) ≠ 0 := by
  intro hzero
  have hre : ‖p.2.1‖ = 0 := by
    have h := congrArg Complex.re hzero
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, Complex.zero_re] at h
    exact h
  have him : ‖p.2.2‖ = 0 := by
    have h := congrArg Complex.im hzero
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.ofReal_re, Complex.I_im, zero_mul,
      one_mul, zero_add, Complex.zero_im] at h
    linarith
  have hmax := hp.1
  rw [hre, him] at hmax
  simp at hmax
  exact not_lt.mpr hmax hd

theorem correctionPlus_ne_zero {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    (‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ) ≠ 0 := by
  intro hzero
  have hre : ‖p.2.1‖ = 0 := by
    have h := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, Complex.zero_re, sub_self,
      add_zero] at h
    exact h
  have him : ‖p.2.2‖ = 0 := by
    have h := congrArg Complex.im hzero
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.ofReal_re, Complex.I_im, zero_mul,
      one_mul, zero_add, Complex.zero_im] at h
    exact h
  have hmax := hp.1
  rw [hre, him] at hmax
  simp at hmax
  exact not_lt.mpr hmax hd

theorem norm_correctionMinus {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    ‖correctionMinus p‖ = 1 := by
  have hpos : 0 < ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ :=
    norm_pos_iff.mpr (correctionMinus_ne_zero hd hp)
  simp [correctionMinus, abs_of_pos hpos, hpos.ne']

theorem norm_correctionPlus {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    ‖correctionPlus p‖ = 1 := by
  have hpos : 0 < ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ :=
    norm_pos_iff.mpr (correctionPlus_ne_zero hd hp)
  simp [correctionPlus, abs_of_pos hpos, hpos.ne']

theorem correctionMinus_re_nonneg {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    0 ≤ (correctionMinus p).re := by
  unfold correctionMinus
  have hpos : 0 < ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ :=
    norm_pos_iff.mpr (correctionMinus_ne_zero hd hp)
  rw [← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub,
    mul_zero, sub_zero, add_zero]
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)

theorem correctionPlus_re_nonneg {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    0 ≤ (correctionPlus p).re := by
  unfold correctionPlus
  have hpos : 0 < ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ :=
    norm_pos_iff.mpr (correctionPlus_ne_zero hd hp)
  rw [← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub,
    mul_zero, sub_zero, add_zero]
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)

theorem continuousOn_correctionMinus {d : ℝ} (hd : 0 < d) :
    ContinuousOn correctionMinus (FlatConfig γ d) := by
  unfold correctionMinus
  have hcont : Continuous
      (fun p : ℂ × ℂ × ℂ =>
        (‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)) := by
    apply Continuous.sub
    · exact Complex.continuous_ofReal.comp
        (continuous_fst.comp continuous_snd).norm
    · exact continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_snd.comp continuous_snd).norm)
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · exact Complex.continuous_ofReal.comp_continuousOn
        hcont.norm.continuousOn
    · intro p hp
      have hpos : 0 < ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ :=
        norm_pos_iff.mpr (correctionMinus_ne_zero hd hp)
      exact_mod_cast hpos.ne'
  · exact hcont.continuousOn

theorem continuousOn_correctionPlus {d : ℝ} (hd : 0 < d) :
    ContinuousOn correctionPlus (FlatConfig γ d) := by
  unfold correctionPlus
  have hcont : Continuous
      (fun p : ℂ × ℂ × ℂ =>
        (‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)) := by
    apply Continuous.add
    · exact Complex.continuous_ofReal.comp
        (continuous_fst.comp continuous_snd).norm
    · exact continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_snd.comp continuous_snd).norm)
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · exact Complex.continuous_ofReal.comp_continuousOn
        hcont.norm.continuousOn
    · intro p hp
      have hpos : 0 < ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ :=
        norm_pos_iff.mpr (correctionPlus_ne_zero hd hp)
      exact_mod_cast hpos.ne'
  · exact hcont.continuousOn

/-- The first side direction is `flatDir` times the correction
factor.  This is the normalized form of
`sideVecMinus_identity`. -/
theorem sideDirMinus_eq_flatDir_mul_correction {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    sideDirMinus p = flatDir p * correctionMinus p := by
  have hp' := hp
  obtain ⟨hmax, heq, -⟩ := hp
  have hId := sideVecMinus_identity heq
  have hA : 0 < ‖p.2.1‖ + ‖p.2.2‖ := by
    have h := hmax
    have h1 : d ≤ ‖p.2.1‖ + ‖p.2.2‖ :=
      le_trans h (by
        rcases le_total ‖p.2.1‖ ‖p.2.2‖ with hle | hle
        · rw [max_eq_right hle]
          exact le_add_of_nonneg_left (norm_nonneg _)
        · rw [max_eq_left hle]
          exact le_add_of_nonneg_right (norm_nonneg _))
    exact lt_of_lt_of_le hd h1
  have hnorm : (‖p.2.1‖ + ‖p.2.2‖) * ‖sideVecMinus p‖ =
      ‖dirVec p‖ * ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hId
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hA] at h
    exact h
  have hs : ‖sideVecMinus p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sideVecMinus_ne_zero hd hp')
  have hD : ‖dirVec p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (dirVec_ne_zero_of_mem_flatConfig hd hp')
  have hq : ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (correctionMinus_ne_zero hd hp')
  have hnormC : ((‖p.2.1‖ + ‖p.2.2‖ : ℝ) : ℂ) *
      (‖sideVecMinus p‖ : ℂ) =
      (‖dirVec p‖ : ℂ) *
        ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ := by
    exact_mod_cast hnorm
  have hsC : (‖sideVecMinus p‖ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hDC : (‖dirVec p‖ : ℂ) ≠ 0 := by exact_mod_cast hD
  have hqC : (‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ : ℂ) ≠ 0 := by
    exact_mod_cast hq
  unfold sideDirMinus flatDir correctionMinus
  field_simp [hsC, hDC, hqC]
  linear_combination
    (‖sideVecMinus p‖ : ℂ) * hId -
      sideVecMinus p * hnormC


/-- The second side direction is `flatDir` times its correction
factor.  Normalized form of `sideVecPlus_identity`. -/
theorem sideDirPlus_eq_flatDir_mul_correction {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    sideDirPlus p = flatDir p * correctionPlus p := by
  have hp' := hp
  obtain ⟨hmax, heq, -⟩ := hp
  have hId := sideVecPlus_identity heq
  have hA : 0 < ‖p.2.1‖ + ‖p.2.2‖ := by
    have h1 : d ≤ ‖p.2.1‖ + ‖p.2.2‖ :=
      le_trans hmax (by
        rcases le_total ‖p.2.1‖ ‖p.2.2‖ with hle | hle
        · rw [max_eq_right hle]
          exact le_add_of_nonneg_left (norm_nonneg _)
        · rw [max_eq_left hle]
          exact le_add_of_nonneg_right (norm_nonneg _))
    exact lt_of_lt_of_le hd h1
  have hnorm : (‖p.2.1‖ + ‖p.2.2‖) * ‖sideVecPlus p‖ =
      ‖dirVec p‖ * ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) hId
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hA] at h
    exact h
  have hs : ‖sideVecPlus p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sideVecPlus_ne_zero hd hp')
  have hD : ‖dirVec p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (dirVec_ne_zero_of_mem_flatConfig hd hp')
  have hq : ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (correctionPlus_ne_zero hd hp')
  have hnormC : ((‖p.2.1‖ + ‖p.2.2‖ : ℝ) : ℂ) *
      (‖sideVecPlus p‖ : ℂ) =
      (‖dirVec p‖ : ℂ) *
        ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ := by
    exact_mod_cast hnorm
  have hsC : (‖sideVecPlus p‖ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hDC : (‖dirVec p‖ : ℂ) ≠ 0 := by exact_mod_cast hD
  have hqC : (‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ : ℂ) ≠ 0 := by
    exact_mod_cast hq
  unfold sideDirPlus flatDir correctionPlus
  field_simp [hsC, hDC, hqC]
  linear_combination
    (‖sideVecPlus p‖ : ℂ) * hId -
      sideVecPlus p * hnormC

/-! ## The correction factor has a continuous square root -/

/-- Half-angle square root of a unit complex number in the
closed right half-plane, `(1+q)/‖1+q‖`.  This is the explicit
reason the side-angle correction is null-homotopic as a loop
factor: it never approaches the branch cut. -/
def sqrtRightHalf (q : ℂ) : ℂ :=
  (‖1 + q‖ : ℂ)⁻¹ * (1 + q)

theorem one_add_ne_zero_of_norm_eq_one_re_nonneg {q : ℂ}
    (hre : 0 ≤ q.re) : 1 + q ≠ 0 := by
  intro hzero
  have h := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h
  linarith

theorem norm_sqrtRightHalf {q : ℂ} (hre : 0 ≤ q.re) :
    ‖sqrtRightHalf q‖ = 1 := by
  have hpos : 0 < ‖1 + q‖ :=
    norm_pos_iff.mpr (one_add_ne_zero_of_norm_eq_one_re_nonneg hre)
  simp [sqrtRightHalf, abs_of_pos hpos, hpos.ne']

theorem sqrtRightHalf_sq {q : ℂ} (hq : ‖q‖ = 1)
    (hre : 0 ≤ q.re) : sqrtRightHalf q ^ 2 = q := by
  have hns : q.re * q.re + q.im * q.im = 1 := by
    have h : Complex.normSq q = 1 := by
      rw [Complex.normSq_eq_norm_sq, hq]
      norm_num
    simpa [Complex.normSq_apply] using h
  have hnormsq : ‖1 + q‖ ^ 2 = 2 + 2 * q.re := by
    calc ‖1 + q‖ ^ 2 = Complex.normSq (1 + q) :=
          (Complex.normSq_eq_norm_sq _).symm
      _ = 2 + 2 * q.re := by
          simp only [Complex.normSq_apply, Complex.add_re,
            Complex.one_re, Complex.add_im, Complex.one_im,
            zero_add]
          linear_combination hns
  have hpos : 0 < ‖1 + q‖ :=
    norm_pos_iff.mpr (one_add_ne_zero_of_norm_eq_one_re_nonneg hre)
  have hposC : (‖1 + q‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold sqrtRightHalf
  field_simp [hposC]
  rw [← Complex.ofReal_pow, hnormsq,
    show ((2 + 2 * q.re : ℝ) : ℂ) = 2 + 2 * (q.re : ℂ) by
      push_cast
      ring]
  apply Complex.ext
  · simp [pow_two, Complex.mul_re, Complex.mul_im]
    linear_combination -hns
  · simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring

theorem continuousOn_sqrtRightHalf :
    ContinuousOn sqrtRightHalf {q : ℂ | 0 ≤ q.re} := by
  unfold sqrtRightHalf
  apply ContinuousOn.mul
  · apply ContinuousOn.inv₀
    · exact Complex.continuous_ofReal.comp_continuousOn
        (continuous_const.add continuous_id).norm.continuousOn
    · intro q hq
      have hpos : 0 < ‖1 + q‖ :=
        norm_pos_iff.mpr
          (one_add_ne_zero_of_norm_eq_one_re_nonneg hq)
      exact_mod_cast hpos.ne'
  · exact (continuous_const.add continuous_id).continuousOn

/-- Square root of the first correction factor, continuous on
`FlatConfig γ d`. -/
def sqrtCorrectionMinus (p : ℂ × ℂ × ℂ) : ℂ :=
  sqrtRightHalf (correctionMinus p)

/-- Square root of the second correction factor. -/
def sqrtCorrectionPlus (p : ℂ × ℂ × ℂ) : ℂ :=
  sqrtRightHalf (correctionPlus p)

theorem norm_sqrtCorrectionMinus {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    ‖sqrtCorrectionMinus p‖ = 1 :=
  norm_sqrtRightHalf (correctionMinus_re_nonneg hd hp)

theorem norm_sqrtCorrectionPlus {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    ‖sqrtCorrectionPlus p‖ = 1 :=
  norm_sqrtRightHalf (correctionPlus_re_nonneg hd hp)

theorem sqrtCorrectionMinus_sq {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    sqrtCorrectionMinus p ^ 2 = correctionMinus p :=
  sqrtRightHalf_sq (norm_correctionMinus hd hp)
    (correctionMinus_re_nonneg hd hp)

theorem sqrtCorrectionPlus_sq {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    sqrtCorrectionPlus p ^ 2 = correctionPlus p :=
  sqrtRightHalf_sq (norm_correctionPlus hd hp)
    (correctionPlus_re_nonneg hd hp)

theorem continuousOn_sqrtCorrectionMinus {d : ℝ} (hd : 0 < d) :
    ContinuousOn sqrtCorrectionMinus (FlatConfig γ d) :=
  continuousOn_sqrtRightHalf.comp
    (continuousOn_correctionMinus hd)
    (fun _p hp => correctionMinus_re_nonneg hd hp)

theorem continuousOn_sqrtCorrectionPlus {d : ℝ} (hd : 0 < d) :
    ContinuousOn sqrtCorrectionPlus (FlatConfig γ d) :=
  continuousOn_sqrtRightHalf.comp
    (continuousOn_correctionPlus hd)
    (fun _p hp => correctionPlus_re_nonneg hd hp)

/-! ## Side-direction winding parity equals `flatDir` parity -/

/-- Multiplying a direction loop by a loop with a continuous
square root does not change winding parity. -/
theorem oddWinding_mul_of_has_sqrt {F G : Circle → Circle}
    (hG : ∃ g : Circle → Circle, Continuous g ∧ ∀ z, g z ^ 2 = G z) :
    OddWinding (fun z => F z * G z) ↔ OddWinding F := by
  obtain ⟨g, hgcont, hg⟩ := hG
  unfold OddWinding
  constructor
  · intro hodd hF
    apply hodd
    obtain ⟨h, hhcont, hh⟩ := hF
    refine ⟨fun z => h z * g z, hhcont.mul hgcont, fun z => ?_⟩
    rw [mul_pow, hh, hg]
  · intro hodd hFG
    apply hodd
    obtain ⟨h, hhcont, hh⟩ := hFG
    refine ⟨fun z => h z * (g z)⁻¹,
      hhcont.mul hgcont.inv, fun z => ?_⟩
    rw [mul_pow, hh, inv_pow, hg]
    simp [mul_assoc]

/-- First side-direction loop of a loop in `FlatConfig γ d`. -/
def sideDirLoopMinus {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) : Circle → Circle :=
  fun z => ⟨sideDirMinus (l z).1,
    mem_sphere_zero_iff_norm.mpr (norm_sideDirMinus hd (l z).2)⟩

/-- Second side-direction loop. -/
def sideDirLoopPlus {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) : Circle → Circle :=
  fun z => ⟨sideDirPlus (l z).1,
    mem_sphere_zero_iff_norm.mpr (norm_sideDirPlus hd (l z).2)⟩

/-- First correction loop. -/
def correctionLoopMinus {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) : Circle → Circle :=
  fun z => ⟨correctionMinus (l z).1,
    mem_sphere_zero_iff_norm.mpr (norm_correctionMinus hd (l z).2)⟩

/-- Second correction loop. -/
def correctionLoopPlus {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) : Circle → Circle :=
  fun z => ⟨correctionPlus (l z).1,
    mem_sphere_zero_iff_norm.mpr (norm_correctionPlus hd (l z).2)⟩

theorem continuous_sideDirLoopMinus {d : ℝ} (hd : 0 < d)
    {l : Circle → ↥(FlatConfig γ d)} (hl : Continuous l) :
    Continuous (sideDirLoopMinus hd l) :=
  Continuous.subtype_mk
    ((continuousOn_sideDirMinus hd).comp_continuous
      (continuous_subtype_val.comp hl) (fun z => (l z).2)) _

theorem continuous_sideDirLoopPlus {d : ℝ} (hd : 0 < d)
    {l : Circle → ↥(FlatConfig γ d)} (hl : Continuous l) :
    Continuous (sideDirLoopPlus hd l) :=
  Continuous.subtype_mk
    ((continuousOn_sideDirPlus hd).comp_continuous
      (continuous_subtype_val.comp hl) (fun z => (l z).2)) _

theorem sideDirLoopMinus_eq_mul {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) :
    sideDirLoopMinus hd l =
      fun z => dirLoop hd l z * correctionLoopMinus hd l z := by
  funext z
  apply Subtype.ext
  show sideDirMinus (l z).1 =
    ((dirLoop hd l z * correctionLoopMinus hd l z : Circle) : ℂ)
  rw [sideDirMinus_eq_flatDir_mul_correction hd (l z).2]
  simp [dirLoop, correctionLoopMinus]

theorem sideDirLoopPlus_eq_mul {d : ℝ} (hd : 0 < d)
    (l : Circle → ↥(FlatConfig γ d)) :
    sideDirLoopPlus hd l =
      fun z => dirLoop hd l z * correctionLoopPlus hd l z := by
  funext z
  apply Subtype.ext
  show sideDirPlus (l z).1 =
    ((dirLoop hd l z * correctionLoopPlus hd l z : Circle) : ℂ)
  rw [sideDirPlus_eq_flatDir_mul_correction hd (l z).2]
  simp [dirLoop, correctionLoopPlus]

theorem correctionLoopMinus_has_sqrt {d : ℝ} (hd : 0 < d)
    {l : Circle → ↥(FlatConfig γ d)} (hl : Continuous l) :
    ∃ g : Circle → Circle, Continuous g ∧
      ∀ z, g z ^ 2 = correctionLoopMinus hd l z := by
  refine ⟨fun z => ⟨sqrtCorrectionMinus (l z).1,
    mem_sphere_zero_iff_norm.mpr
      (norm_sqrtCorrectionMinus hd (l z).2)⟩, ?_, ?_⟩
  · exact Continuous.subtype_mk
      ((continuousOn_sqrtCorrectionMinus hd).comp_continuous
        (continuous_subtype_val.comp hl) (fun z => (l z).2)) _
  · intro z
    apply Subtype.ext
    show sqrtCorrectionMinus (l z).1 ^ 2 = correctionMinus (l z).1
    exact sqrtCorrectionMinus_sq hd (l z).2

theorem correctionLoopPlus_has_sqrt {d : ℝ} (hd : 0 < d)
    {l : Circle → ↥(FlatConfig γ d)} (hl : Continuous l) :
    ∃ g : Circle → Circle, Continuous g ∧
      ∀ z, g z ^ 2 = correctionLoopPlus hd l z := by
  refine ⟨fun z => ⟨sqrtCorrectionPlus (l z).1,
    mem_sphere_zero_iff_norm.mpr
      (norm_sqrtCorrectionPlus hd (l z).2)⟩, ?_, ?_⟩
  · exact Continuous.subtype_mk
      ((continuousOn_sqrtCorrectionPlus hd).comp_continuous
        (continuous_subtype_val.comp hl) (fun z => (l z).2)) _
  · intro z
    apply Subtype.ext
    show sqrtCorrectionPlus (l z).1 ^ 2 = correctionPlus (l z).1
    exact sqrtCorrectionPlus_sq hd (l z).2

/-- **Side winding parity = diagonal winding parity.**  The
unknown `arctan(‖W‖/‖V‖)` correction does not affect winding
parity along a loop, because the correction loop has a
continuous square root.  It does affect surjectivity transfer;
parity and surjectivity behave differently here. -/
theorem oddWinding_sideDirLoopMinus_iff {d : ℝ} (hd : 0 < d)
    {l : Circle → ↥(FlatConfig γ d)} (hl : Continuous l) :
    OddWinding (sideDirLoopMinus hd l) ↔
      OddWinding (dirLoop hd l) := by
  rw [sideDirLoopMinus_eq_mul]
  exact oddWinding_mul_of_has_sqrt
    (correctionLoopMinus_has_sqrt hd hl)

theorem oddWinding_sideDirLoopPlus_iff {d : ℝ} (hd : 0 < d)
    {l : Circle → ↥(FlatConfig γ d)} (hl : Continuous l) :
    OddWinding (sideDirLoopPlus hd l) ↔
      OddWinding (dirLoop hd l) := by
  rw [sideDirLoopPlus_eq_mul]
  exact oddWinding_mul_of_has_sqrt
    (correctionLoopPlus_has_sqrt hd hl)


/-! ## The Nielsen family hypothesis and sign constancy -/

/-- A configuration has a side parallel to the oriented
direction `u` (either side pair).  Nielsen's theorem gives
this for the line through `u`, for some configuration in
`FlatConfig γ d` at a uniform floor; it does not give a
connected family containing such configurations for all `u`. -/
def SideParallel (p : ℂ × ℂ × ℂ) (u : Circle) : Prop :=
  (∃ t : ℝ, t ≠ 0 ∧ sideVecMinus p = (t : ℂ) * (u : ℂ)) ∨
  (∃ t : ℝ, t ≠ 0 ∧ sideVecPlus p = (t : ℂ) * (u : ℂ))

/-- **Nielsen family, as a hypothesis.**  A single connected
subset `K ⊆ FlatConfig γ d` meeting every oriented side
direction.  This is the strongest branch-like conclusion one
could hope to extract from Nielsen's mountain-climbing proof
plus varying the line; it is *assumed*, not proved, here, and
the research note explains why the proof does not obviously
supply it (connectedness in the proof is in the separation
parameter for fixed line, in parallelogram space, and the
continuous case is by polygonal approximation).  Even granted,
it does not close route (2): see
`imbalance_pos_iff_of_mem_connected` and
`countermodel_nielsen_family`. -/
structure ConnectedNielsenFamily (γ : Circle → ℂ) {d : ℝ} (hd : 0 < d) where
  K : Set ↥(FlatConfig γ d)
  connected : IsConnected K
  side_surjective : ∀ u : Circle, ∃ p ∈ K, SideParallel p.1 u

/-- Imbalance sign is constant on a connected subset of
`FlatConfig γ d` under square exclusion.  In particular a
connected Nielsen family, however side-surjective, lives in
one sign class; alternating restriction, ratio control, and
side-surjectivity do not change this. -/
theorem imbalance_pos_iff_of_mem_connected {d : ℝ} (hd : 0 < d)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ))
    {K : Set ↥(FlatConfig γ d)} (hK : IsConnected K)
    {p q : ↥(FlatConfig γ d)} (hp : p ∈ K) (hq : q ∈ K) :
    0 < imbalance p.1 ↔ 0 < imbalance q.1 := by
  set φ : ↥(FlatConfig γ d) → ℝ := fun r => imbalance r.1 with hφ
  have hφcont : Continuous φ :=
    continuous_imbalance.comp continuous_subtype_val
  have hne : ∀ r : ↥(FlatConfig γ d), φ r ≠ 0 :=
    fun r => imbalance_ne_zero_of_no_square hd miss r.2
  have key : ∀ {a b : ↥(FlatConfig γ d)}, a ∈ K → b ∈ K →
      0 < φ a → ¬ φ b < 0 := by
    intro a b ha hb hapos hbneg
    obtain ⟨r, -, hr0⟩ :=
      hK.isPreconnected.intermediate_value hb ha
        hφcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (φ b) (φ a) from
          ⟨le_of_lt hbneg, le_of_lt hapos⟩)
    exact hne r hr0
  constructor
  · intro hpos
    by_contra hnot
    have hneg : φ q < 0 :=
      lt_of_le_of_ne (le_of_not_gt hnot) (hne q)
    exact key hp hq hpos hneg
  · intro hpos
    by_contra hnot
    have hneg : φ p < 0 :=
      lt_of_le_of_ne (le_of_not_gt hnot) (hne p)
    exact key hq hp hpos hneg

/-- Imbalance sign is constant along a path in
`FlatConfig γ d` under square exclusion.  A mountain-climbing
traverse, even if it lay in `FlatConfig` (the intermediate
parallelograms do not), could not change the sign. -/
theorem imbalance_pos_iff_of_path {d : ℝ} (hd : 0 < d)
    (miss : ¬ SquarePeg.Exchange.HasCenteredSquare (range γ))
    {l : I → ↥(FlatConfig γ d)} (hl : Continuous l)
    (s t : I) :
    0 < imbalance (l s).1 ↔ 0 < imbalance (l t).1 := by
  have hK : IsConnected (Set.range l) := by
    have h := isConnected_univ.image l hl.continuousOn
    rwa [Set.image_univ] at h
  exact imbalance_pos_iff_of_mem_connected hd miss hK
    ⟨s, rfl⟩ ⟨t, rfl⟩

/-- Quarter-turn of a point of `FlatConfig γ d`. -/
def stepPoint {d : ℝ} (p : ↥(FlatConfig γ d)) :
    ↥(FlatConfig γ d) :=
  ⟨step p.1, step_mem_flatConfig p.2⟩

theorem imbalance_stepPoint {d : ℝ} (p : ↥(FlatConfig γ d)) :
    imbalance (stepPoint p).1 = -imbalance p.1 :=
  imbalance_step p.1

/-- A connected subset of `FlatConfig γ d` containing a point
and its quarter-turn contains a square.  Hence a connected
Nielsen family cannot be `step`-invariant, or meet its
`step`-image, without a square already present. -/
theorem square_of_connected_step_mem {d : ℝ} (hd : 0 < d)
    {K : Set ↥(FlatConfig γ d)} (hK : IsConnected K)
    {p : ↥(FlatConfig γ d)} (hp : p ∈ K)
    (hstep : stepPoint p ∈ K) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  have hsign := imbalance_pos_iff_of_mem_connected hd miss hK hp hstep
  rw [imbalance_stepPoint] at hsign
  have hne : imbalance p.1 ≠ 0 :=
    imbalance_ne_zero_of_no_square hd miss p.2
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have : 0 < -imbalance p.1 := by linarith
    exact absurd (hsign.mpr this) (not_lt.mpr hneg.le)
  · have : ¬ 0 < -imbalance p.1 := by linarith
    exact this (hsign.mp hpos)

/-- Nielsen-family form: if the connected side-surjective
family meets its quarter-turn image, there is a square.
Connectedness and side-surjectivity alone do not provide the
meeting; see the countermodel below. -/
theorem square_of_connectedNielsenFamily_meets_step {d : ℝ} (hd : 0 < d)
    (N : ConnectedNielsenFamily γ hd)
    (h : ∃ p ∈ N.K, stepPoint p ∈ N.K) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  obtain ⟨p, hp, hstep⟩ := h
  exact square_of_connected_step_mem hd N.connected hp hstep

/-! ## Side-direction branches: the exact extra input -/

/-- A finite family of continuous branches over the oriented
side-direction circle: each branch has a chosen side pair
(`side i = true` for `sideVecMinus`, `false` for
`sideVecPlus`) whose normalized direction is `phase i * u`,
the family is `step`-permuted up to homotopy, and the branch
count is odd.

This is what a Nielsen branch structure would have to supply
to reach `H_cyc`.  Mountain climbing supplies branches in the
separation parameter for fixed line, not branches over the
line direction, and no finiteness, permutation, or oddness. -/
structure SideBranchFamily (γ : Circle → ℂ) {d : ℝ}
    (hd : 0 < d) where
  ι : Type
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  branch : ι → Circle → ↥(FlatConfig γ d)
  phase : ι → Circle
  side : ι → Bool
  continuous_branch : ∀ i, Continuous (branch i)
  sideDir_branch : ∀ i u,
    (if side i then sideDirMinus (branch i u).1
     else sideDirPlus (branch i u).1) =
      ((phase i * u : Circle) : ℂ)
  perm : Equiv.Perm ι
  homotopic_step : ∀ i,
    LoopHomotopic (stepLoop (branch i)) (branch (perm i))
  odd_card : Odd (Fintype.card ι)

/-- Side-direction branches with odd count and
`step`-permutation give `H_cyc`: each branch side-direction
loop is a constant rotation of the identity, hence odd
winding, and side winding parity equals `flatDir` winding
parity by `oddWinding_sideDirLoopMinus_iff` /
`oddWinding_sideDirLoopPlus_iff`.  The unknown
`arctan(‖W‖/‖V‖)` correction is harmless at loop level. -/
theorem hcyc_of_sideBranchFamily {d : ℝ} (hd : 0 < d)
    (B : SideBranchFamily γ hd) : HCyc γ hd := by
  letI := B.fintype
  letI := B.decidableEq
  refine ⟨B.ι, B.fintype, B.decidableEq, B.branch, B.perm,
    B.continuous_branch, B.homotopic_step, Finset.univ, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_univ, true_iff]
    have hsideOdd :
        OddWinding (if B.side i then sideDirLoopMinus hd (B.branch i)
          else sideDirLoopPlus hd (B.branch i)) := by
      have hloop :
          (if B.side i then sideDirLoopMinus hd (B.branch i)
           else sideDirLoopPlus hd (B.branch i)) =
            fun u => B.phase i * u := by
        funext u
        apply Subtype.ext
        cases hside : B.side i
        · simp only [Bool.false_eq_true, if_false]
          show sideDirPlus (B.branch i u).1 =
            ((B.phase i * u : Circle) : ℂ)
          have h := B.sideDir_branch i u
          rw [hside] at h
          simpa using h
        · simp only [if_true]
          show sideDirMinus (B.branch i u).1 =
            ((B.phase i * u : Circle) : ℂ)
          have h := B.sideDir_branch i u
          rw [hside] at h
          simpa using h
      rw [hloop, oddWinding_const_mul_iff]
      exact oddWinding_id
    cases hside : B.side i
    · rw [hside] at hsideOdd
      simp only [Bool.false_eq_true, if_false] at hsideOdd
      exact (oddWinding_sideDirLoopPlus_iff hd
        (B.continuous_branch i)).mp hsideOdd
    · rw [hside] at hsideOdd
      simp only [if_true] at hsideOdd
      exact (oddWinding_sideDirLoopMinus_iff hd
        (B.continuous_branch i)).mp hsideOdd
  · rw [Finset.card_univ]
    exact B.odd_card

/-- Hence a side branch family forces a centered square.
Conditional: constructing the family is the open input. -/
theorem square_of_sideBranchFamily {d : ℝ} (hd : 0 < d)
    (B : SideBranchFamily γ hd) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) :=
  square_of_hcyc hd (hcyc_of_sideBranchFamily hd B)

/-! ## Countermodel: connected side-surjective family, no square -/

/-- Side direction in the abstract two-circle countermodel,
decorated with constant ratio `r = 2`: the correction angle is
`-arctan 2`, consistent with positive imbalance `δ = 1` on the
`true` circle.  Ratio control is therefore already present in
the countermodel and does not rescue connectedness. -/
def countermodelSideDir (x : Circle × Bool) : Circle :=
  x.1 * Circle.exp (-Real.arctan 2)

/-- The countermodel carries a connected, side-surjective
family with constant positive imbalance, exchanged by `τ`
with the other sign class, and `δ` nowhere zero.  So
connectedness + side-surjectivity + constant ratio decoration
+ alternating label (constant on the family), as formal data,
do not force both signs, a `step`-meeting, odd parity, or a
square.  This is a statement about the formalism, not about
an actual Jordan curve. -/
theorem countermodel_nielsen_family :
    IsConnected (univ ×ˢ {true} : Set (Circle × Bool)) ∧
    (∀ u : Circle, ∃ x ∈ (univ ×ˢ {true} : Set (Circle × Bool)),
      countermodelSideDir x = u) ∧
    (∀ x ∈ (univ ×ˢ {true} : Set (Circle × Bool)),
      Countermodel.δ x = 1) ∧
    Countermodel.τ '' (univ ×ˢ {true} : Set (Circle × Bool)) =
      univ ×ˢ {false} ∧
    ∀ x : Circle × Bool, Countermodel.δ x ≠ 0 := by
  refine ⟨Countermodel.sign_class_connected true, ?_, ?_, ?_,
    Countermodel.δ_ne_zero⟩
  · intro u
    refine ⟨(u * (Circle.exp (-Real.arctan 2))⁻¹, true),
      ⟨mem_univ _, rfl⟩, ?_⟩
    unfold countermodelSideDir
    simp [mul_assoc]
  · rintro ⟨z, b⟩ ⟨-, hb⟩
    simp only [mem_singleton_iff] at hb
    rw [hb]
    rfl
  · have h := Countermodel.τ_image_sign_class true
    simpa using h


/-! ## `RP¹`-periodic Nielsen selection forces a square -/

/-- First side direction as a circle-valued map on
`FlatConfig γ d`. -/
def sideDirMinusCircle {d : ℝ} (hd : 0 < d) :
    ↥(FlatConfig γ d) → Circle :=
  fun p => ⟨sideDirMinus p.1,
    mem_sphere_zero_iff_norm.mpr (norm_sideDirMinus hd p.2)⟩

/-- Second side direction as a circle-valued map. -/
def sideDirPlusCircle {d : ℝ} (hd : 0 < d) :
    ↥(FlatConfig γ d) → Circle :=
  fun p => ⟨sideDirPlus p.1,
    mem_sphere_zero_iff_norm.mpr (norm_sideDirPlus hd p.2)⟩

theorem continuous_flatDirCircle {d : ℝ} (hd : 0 < d) :
    Continuous (flatDirCircle (γ := γ) hd) :=
  Continuous.subtype_mk
    ((continuousOn_flatDir hd).comp_continuous
      continuous_subtype_val (fun p => p.2)) _

theorem correctionMinus_re {d : ℝ} (_hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (_hp : p ∈ FlatConfig γ d) :
    (correctionMinus p).re =
      ‖p.2.1‖ / ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ := by
  unfold correctionMinus
  rw [← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    sub_zero, mul_zero, add_zero]
  rw [div_eq_inv_mul]

theorem correctionMinus_im {d : ℝ} (_hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (_hp : p ∈ FlatConfig γ d) :
    (correctionMinus p).im =
      -‖p.2.2‖ / ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ := by
  unfold correctionMinus
  rw [← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, mul_zero, sub_zero, add_zero]
  rw [div_eq_inv_mul]; ring

theorem correctionPlus_re {d : ℝ} (_hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (_hp : p ∈ FlatConfig γ d) :
    (correctionPlus p).re =
      ‖p.2.1‖ / ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ := by
  unfold correctionPlus
  rw [← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    add_zero, mul_zero, sub_zero]
  rw [div_eq_inv_mul]

theorem correctionPlus_im {d : ℝ} (_hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (_hp : p ∈ FlatConfig γ d) :
    (correctionPlus p).im =
      ‖p.2.2‖ / ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ := by
  unfold correctionPlus
  rw [← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, mul_zero, add_zero]
  rw [div_eq_inv_mul]

theorem normSq_correction_arg_minus (p : ℂ × ℂ × ℂ) :
    ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ ^ 2 =
      ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

theorem normSq_correction_arg_plus (p : ℂ × ℂ × ℂ) :
    ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ ^ 2 =
      ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

theorem correctionMinus_sq_re {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    (correctionMinus p ^ 2).re =
      (‖p.2.1‖ ^ 2 - ‖p.2.2‖ ^ 2) /
        (‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) := by
  have hden : ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≠ 0 := by
    have hmax := hp.1
    have hpos : 0 < ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
      rcases le_total ‖p.2.1‖ ‖p.2.2‖ with hle | hle
      · rw [max_eq_right hle] at hmax
        have : 0 < ‖p.2.2‖ := lt_of_lt_of_le hd hmax
        positivity
      · rw [max_eq_left hle] at hmax
        have : 0 < ‖p.2.1‖ := lt_of_lt_of_le hd hmax
        positivity
    exact hpos.ne'
  have hnorm : ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (correctionMinus_ne_zero hd hp)
  rw [pow_two, Complex.mul_re, correctionMinus_re hd hp,
    correctionMinus_im hd hp]
  have hnormsq2 :
      ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ *
        ‖(‖p.2.1‖ : ℂ) - Complex.I * (‖p.2.2‖ : ℂ)‖ =
        ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
    have h := normSq_correction_arg_minus p
    rwa [pow_two] at h
  field_simp
  rw [hnormsq2]
  ring

theorem correctionPlus_sq_re {d : ℝ} (hd : 0 < d)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ FlatConfig γ d) :
    (correctionPlus p ^ 2).re =
      (‖p.2.1‖ ^ 2 - ‖p.2.2‖ ^ 2) /
        (‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2) := by
  have hden : ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≠ 0 := by
    have hmax := hp.1
    have hpos : 0 < ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
      rcases le_total ‖p.2.1‖ ‖p.2.2‖ with hle | hle
      · rw [max_eq_right hle] at hmax
        have : 0 < ‖p.2.2‖ := lt_of_lt_of_le hd hmax
        positivity
      · rw [max_eq_left hle] at hmax
        have : 0 < ‖p.2.1‖ := lt_of_lt_of_le hd hmax
        positivity
    exact hpos.ne'
  have hnorm : ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (correctionPlus_ne_zero hd hp)
  rw [pow_two, Complex.mul_re, correctionPlus_re hd hp,
    correctionPlus_im hd hp]
  have hnormsq2 :
      ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ *
        ‖(‖p.2.1‖ : ℂ) + Complex.I * (‖p.2.2‖ : ℂ)‖ =
        ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 := by
    have h := normSq_correction_arg_plus p
    rwa [pow_two] at h
  field_simp
  rw [hnormsq2]
  ring

/-- A direction loop lying in the open right half-plane has a
continuous square root, via the argument branch. -/
theorem has_sqrt_of_re_pos {H : Circle → Circle}
    (hH : Continuous H) (hre : ∀ w, 0 < ((H w : ℂ)).re) :
    ∃ g : Circle → Circle, Continuous g ∧ ∀ w, g w ^ 2 = H w := by
  have hsl : ∀ w, (H w : ℂ) ∈ Complex.slitPlane :=
    fun w => Or.inl (hre w)
  have harg : Continuous (fun w => Complex.arg (H w : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact ContinuousAt.comp'
      (Complex.continuousAt_arg (hsl w))
      (continuous_subtype_val.comp hH).continuousAt
  refine ⟨fun w => Circle.exp (Complex.arg (H w : ℂ) / 2),
    Circle.exp.continuous.comp (harg.div_const 2), fun w => ?_⟩
  rw [pow_two, ← Circle.exp_add]
  have h2 : Complex.arg (H w : ℂ) / 2 +
      Complex.arg (H w : ℂ) / 2 = Complex.arg (H w : ℂ) := by ring
  rw [h2, Circle.exp_arg]

/-- A direction loop lying in the open left half-plane also
has a continuous square root: apply the right-half-plane case
to its negation and correct by `i`. -/
theorem has_sqrt_of_re_neg {H : Circle → Circle}
    (hH : Continuous H) (hre : ∀ w, ((H w : ℂ)).re < 0) :
    ∃ g : Circle → Circle, Continuous g ∧ ∀ w, g w ^ 2 = H w := by
  set m1 : Circle :=
    ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩ with hm1def
  obtain ⟨g, hgcont, hg⟩ := has_sqrt_of_re_pos
    (H := fun w => m1 * H w)
    (continuous_const.mul hH) (by
      intro w
      show 0 < ((m1 * H w : Circle) : ℂ).re
      simp [hm1def, hre w])
  refine ⟨fun w => Countermodel.iCircle * g w,
    continuous_const.mul hgcont, fun w => ?_⟩
  rw [mul_pow, hg]
  have hi2 : Countermodel.iCircle ^ 2 = m1 := by
    apply Subtype.ext
    simp [pow_two, hm1def]
  rw [hi2, ← mul_assoc]
  have hm1 : m1 * m1 = 1 := by
    apply Subtype.ext
    simp [hm1def]
  rw [hm1, one_mul]

/-- **`RP¹`-periodic Nielsen selection forces a square.**
Encode an unoriented side line by its squared oriented
direction `w ∈ Circle`: a continuous selection
`s : Circle → FlatConfig γ d` whose chosen side direction
squares to `w` for every `w` — literal period-`π` selection
over `RP¹`, branch switching between the two side pairs
allowed, flat points allowed — contains a square.

This is strictly stronger than Nielsen existence and than a
connected side-surjective family: an oriented selection
(period `2π`) exists in the countermodel, and the difference
is exactly the parity obstruction.  Proof: for
`H(w) = flatDir(s w)² / w`, either side branch gives
`re H(w) = (‖V‖² - ‖W‖²)/(‖V‖² + ‖W‖²)`, whose sign is
constant under square exclusion; a half-plane loop `H` has a
square root, which would give a square root of the identity
loop, contradicting `oddWinding_id`. -/
theorem square_of_nielsen_rp1_selection {d : ℝ} (hd : 0 < d)
    {s : Circle → ↥(FlatConfig γ d)} (hs : Continuous s)
    (hside : ∀ w : Circle,
      (sideDirMinusCircle hd (s w)) ^ 2 = w ∨
      (sideDirPlusCircle hd (s w)) ^ 2 = w) :
    SquarePeg.Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  set H : Circle → Circle :=
    fun w => (flatDirCircle hd (s w)) ^ 2 / w with hHdef
  have hHcont : Continuous H :=
    ((continuous_flatDirCircle hd |>.comp hs).pow 2).div'
      continuous_id
  -- Real part of `H`, in either side branch.
  have hre_formula : ∀ w : Circle,
      ((H w : ℂ)).re =
        (‖(s w).1.2.1‖ ^ 2 - ‖(s w).1.2.2‖ ^ 2) /
          (‖(s w).1.2.1‖ ^ 2 + ‖(s w).1.2.2‖ ^ 2) := by
    intro w
    have hflat_ne : flatDir (s w).1 ≠ 0 := by
      have h := norm_flatDir hd (s w).2
      intro hzero
      rw [hzero] at h
      simp at h
    have hw_ne : (w : ℂ) ≠ 0 := by
      intro hzero
      have h := w.norm_coe
      rw [hzero] at h
      simp at h
    have hHcoe : ((H w : ℂ)) = flatDir (s w).1 ^ 2 / (w : ℂ) := by
      simp [hHdef, flatDirCircle, pow_two]
    rcases hside w with hminus | hplus
    · have h2 : (sideDirMinus (s w).1) ^ 2 = (w : ℂ) := by
        have h := congrArg (fun z : Circle => (z : ℂ)) hminus
        simpa [sideDirMinusCircle, pow_two] using h
      rw [sideDirMinus_eq_flatDir_mul_correction hd (s w).2] at h2
      have hcorr_ne : correctionMinus (s w).1 ≠ 0 := by
        intro hzero
        have h := norm_correctionMinus hd (s w).2
        rw [hzero] at h
        simp at h
      have hHeq : ((H w : ℂ)) = (correctionMinus (s w).1 ^ 2)⁻¹ := by
        rw [hHcoe, ← h2]
        field_simp [hflat_ne, hcorr_ne]
        ring
      rw [hHeq, Complex.inv_re]
      have hns : Complex.normSq (correctionMinus (s w).1 ^ 2) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_pow,
          norm_correctionMinus hd (s w).2]
        norm_num
      rw [hns, div_one, correctionMinus_sq_re hd (s w).2]
    · have h2 : (sideDirPlus (s w).1) ^ 2 = (w : ℂ) := by
        have h := congrArg (fun z : Circle => (z : ℂ)) hplus
        simpa [sideDirPlusCircle, pow_two] using h
      rw [sideDirPlus_eq_flatDir_mul_correction hd (s w).2] at h2
      have hcorr_ne : correctionPlus (s w).1 ≠ 0 := by
        intro hzero
        have h := norm_correctionPlus hd (s w).2
        rw [hzero] at h
        simp at h
      have hHeq : ((H w : ℂ)) = (correctionPlus (s w).1 ^ 2)⁻¹ := by
        rw [hHcoe, ← h2]
        field_simp [hflat_ne, hcorr_ne]
        ring
      rw [hHeq, Complex.inv_re]
      have hns : Complex.normSq (correctionPlus (s w).1 ^ 2) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_pow,
          norm_correctionPlus hd (s w).2]
        norm_num
      rw [hns, div_one, correctionPlus_sq_re hd (s w).2]
  -- Sign of `re H` is opposite to imbalance sign, never zero.
  have hsign : ∀ w : Circle,
      (0 < ((H w : ℂ)).re ↔ imbalance (s w).1 < 0) ∧
      ((H w : ℂ)).re ≠ 0 := by
    intro w
    have hden : 0 < ‖(s w).1.2.1‖ ^ 2 + ‖(s w).1.2.2‖ ^ 2 := by
      have hmax := (s w).2.1
      rcases le_total ‖(s w).1.2.1‖ ‖(s w).1.2.2‖ with hle | hle
      · rw [max_eq_right hle] at hmax
        have hpos : 0 < ‖(s w).1.2.2‖ := lt_of_lt_of_le hd hmax
        positivity
      · rw [max_eq_left hle] at hmax
        have hpos : 0 < ‖(s w).1.2.1‖ := lt_of_lt_of_le hd hmax
        positivity
    have hne : imbalance (s w).1 ≠ 0 :=
      imbalance_ne_zero_of_no_square hd miss (s w).2
    constructor
    · rw [hre_formula w, div_pos_iff_of_pos_right hden]
      unfold imbalance
      constructor
      · intro h
        nlinarith [norm_nonneg (s w).1.2.1, norm_nonneg (s w).1.2.2,
          sq_nonneg (‖(s w).1.2.1‖ - ‖(s w).1.2.2‖)]
      · intro h
        nlinarith [norm_nonneg (s w).1.2.1, norm_nonneg (s w).1.2.2]
    · rw [hre_formula w]
      apply div_ne_zero _ hden.ne'
      intro hzero
      apply hne
      unfold imbalance
      have hsq : ‖(s w).1.2.1‖ ^ 2 = ‖(s w).1.2.2‖ ^ 2 := by
        linarith [sub_eq_zero.mp hzero]
      have habs : ‖(s w).1.2.1‖ = ‖(s w).1.2.2‖ := by
        have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
        rwa [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (norm_nonneg _)] at h
      linarith
  -- Imbalance sign is constant along the selection.
  have hK : IsConnected (Set.range s) := by
    haveI : ConnectedSpace Circle :=
      Function.Surjective.connectedSpace (f := Circle.exp)
        (fun z => ⟨_, Circle.exp_arg z⟩) Circle.exp.continuous
    have h := isConnected_univ.image s hs.continuousOn
    rwa [Set.image_univ] at h
  have hconst : ∀ w : Circle,
      (0 < imbalance (s w).1 ↔ 0 < imbalance (s 1).1) :=
    fun w => imbalance_pos_iff_of_mem_connected hd miss hK
      ⟨w, rfl⟩ ⟨1, rfl⟩
  -- Hence `H` lies in one open half-plane and has a square root.
  obtain ⟨h, hhcont, hh⟩ : ∃ g : Circle → Circle,
      Continuous g ∧ ∀ w, g w ^ 2 = H w := by
    rcases lt_or_gt_of_ne
        (imbalance_ne_zero_of_no_square hd miss (s 1).2) with
      hneg | hpos
    · apply has_sqrt_of_re_pos hHcont
      intro w
      rw [(hsign w).1]
      rcases lt_or_gt_of_ne
          (imbalance_ne_zero_of_no_square hd miss (s w).2) with
        hnegw | hposw
      · exact hnegw
      · exact absurd ((hconst w).mp hposw) (not_lt.mpr hneg.le)
    · apply has_sqrt_of_re_neg hHcont
      intro w
      have hposw : 0 < imbalance (s w).1 := (hconst w).mpr hpos
      have hre_ne := (hsign w).2
      rcases lt_or_gt_of_ne hre_ne with hre_neg | hre_pos
      · exact hre_neg
      · have hnegw : imbalance (s w).1 < 0 := (hsign w).1.mp hre_pos
        linarith
  -- Then the identity loop has a square root, contradiction.
  apply oddWinding_id
  refine ⟨fun w => flatDirCircle hd (s w) / h w,
    ((continuous_flatDirCircle hd).comp hs).div' hhcont, fun w => ?_⟩
  rw [div_pow, hh]
  show (flatDirCircle hd (s w)) ^ 2 / H w = w
  rw [hHdef]
  simp only []
  rw [div_div_eq_mul_div, mul_comm ((flatDirCircle hd (s w)) ^ 2) w,
    mul_div_assoc, div_self', mul_one]

end SquarePeg.NielsenFamily
end
