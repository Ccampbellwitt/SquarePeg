import SquarePeg.PinchLoopLinking
import SquarePeg.ChordDegree

/-!
# Common-winding pocket coupling

Forty-seventh pass (December 25).  Collin chose
"Common-winding pocket coupling".  Pass 45 killed the
pinch-loop winding *difference*: at the canonical same-level
contacts it is exactly zero, so the loop winds the same
number of times around both predictions.  The surviving
quantity is that common value `w` -- `1` in both designs
(split-lobe and the best hill-climb candidate, complementary
loop `0`), separating the exterior slit from the
predictions.  This pass asks whether `w` couples to pivot
sign, height infimum, or `HalfSubfamily`, i.e. whether the
pocket position of the contact arc can exclude the protected
incoherent branch.

Pass criteria, stated in advance.  Close: `w` couples to
pivot/height/`HalfSubfamily`, modulo named Jordan
hypotheses, giving a square or a half-subfamily.  Kill: `w`
is forced to a package value with no coupling content, or
independent of pivot/height in a model with incoherence.
Conditional: an exact formula for `w` with named hypotheses
and identified strength.

Verdict: conditional, with coupling killed as a formalism.
The common winding has an exact formula
(`pinchWind_eq_psi_add_P`, `pinchWind_eq_psi_add_PR`): under
`UnitPair`, calibration makes `t ↦ ψ (γ t) Z + t + 1/2` an
argument lift of `γ t - Z` in turns, the segment return
contributes nothing at either prediction, and

  `pinchWind A u v τu τv P
     = (ψ (γ v) P - ψ (γ u) P) + (v - u)`,

likewise at `P * R`.  The contact positions `τu, τv` and
their order do not enter at all (`pinchWind_tau_indep_P`):
the value depends only on the arc.  The complementary loop
satisfies `w + w' = 1` with no contact hypothesis
(`pinchWind_add_complementary_P`), the total winding of `γ`
around the interior prediction being `1` by calibration and
periodicity of `ψ` as a point function.  At the canonical
same-level contacts the common value is an integer
(`exists_commonWind_int`) and the complementary common
value is `1 - w`.  But nothing in the package determines
`w`: the formula shows `w` is exactly the `ψ`-excursion over
the contact arc up to the known term `v - u`
(`pinchWind_P_eq_one_iff`, `pinchWind_P_eq_zero_iff`), and
the `Sectors` axioms constrain `ψ` only modulo `1` at
marks/contacts and in total over a period -- the unbounded
integer freedom of pass 30.  Height coupling is killed
concretely: rescaling `ρ` makes the wall height smaller
than any prescribed `ε` in a genuine `UnitPair` package
with the same locus and the same `w` formula
(`commonWind_height_blind`).  At the formalism level both
values are compatible with protected incoherence: the
folded arc of pass 19, compact, preconnected, ordered,
sign-incoherent, with height/leg floors `1`, carries an
assigned loop of winding `0` and one of winding `1` around
`P` (`abstract_commonWind_incoherent`).  Genuinely, toy
Jordan bay polygons with the same contact order and total
winding `1` realize both `w = 1` and `w = 0`, and a
non-simple spiral realizes `w = 2`, `w' = -1`
(`research/2026-12-25-common-winding.py`, float): the bound
`w ∈ {0, 1}` needs the Jordan-loop input, isolated here as
the named hypothesis `PinchJordanBound`, under which both
loops embedded gives the dichotomy `(w, w') = (1, 0)` or
`(0, 1)` (`commonWind_dichotomy_of_jordanBound`).  Which
alternative holds is pocket position of the arc -- plane
data of the `Reading`, blind to the joining family exactly
as `Φ` was pivot-blind.  A coupling theorem would have to
connect `T`-liftability to `ψ`-excursion on the contact
arc, the same square-strength gap as
`PhaseHeightCompatibility`.  Route (2), C4, and ROOT remain
open.
-/

noncomputable section
namespace SquarePeg.CommonWinding
open Set Filter Topology Real SidePasting Transport Mirror Nested
  AlignedIncidence
  ParentPath WallSlice SignCoherence ComponentEnds OuterFold
  SignCrossingBridge CoherenceExclusion Encounter GapWinding
  NonCollapseEnd ChartBundle PhaseHeightChart PhasePivotBound
  WingWinding SheetSeparation FatRightWing NestingCrossing
  PocketContactOrder SpiralCorridor PinchBay LinkingInvariant
  PinchLoopLinking ChordDegree
open scoped unitInterval ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}
  {T : Set Triple}

/-- The common winding of the pinch loop: its winding around
`P`, which at same-level contacts equals its winding around
`P * R` (pass 45). -/
def commonWind (A : Reading) (u v τu τv : ℝ) : ℝ :=
  pinchWind A u v τu τv P

/-- The contact positions do not enter the pinch winding at
`P`: the segment return has constant argument there, so the
value depends only on the arc.  Contact order is invisible. -/
theorem pinchWind_tau_indep_P {u v τu τv τu' τv' : ℝ}
    (hτu : τu ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1)
    (hτu' : τu' ∈ Ioo (0 : ℝ) 1) (hτv' : τv' ∈ Ioo (0 : ℝ) 1) :
    pinchWind A u v τu τv P = pinchWind A u v τu' τv' P := by
  unfold pinchWind
  rw [segReturn_change_P hτu hτv, segReturn_change_P hτu' hτv']

/-- The contact positions do not enter the pinch winding at
`P * R` either. -/
theorem pinchWind_tau_indep_PR {u v τu τv τu' τv' : ℝ}
    (hτu : τu ∈ Ioo (0 : ℝ) 1) (hτv : τv ∈ Ioo (0 : ℝ) 1)
    (hτu' : τu' ∈ Ioo (0 : ℝ) 1) (hτv' : τv' ∈ Ioo (0 : ℝ) 1) :
    pinchWind A u v τu τv (P * A.R)
      = pinchWind A u v τu' τv' (P * A.R) := by
  unfold pinchWind
  rw [segReturn_change_PR hτu hτv, segReturn_change_PR hτu' hτv']

private theorem bearing_neg'' {z : ℂ} (hz : z ≠ 0) :
    bearing (-z) = Circle.exp π * bearing z := by
  apply Circle.ext
  rw [Circle.coe_mul, Circle.coe_exp,
    PinchLoopLinking.coe_bearing' (neg_ne_zero.mpr hz),
    PinchLoopLinking.coe_bearing' hz, norm_neg,
    Complex.exp_pi_mul_I]
  simp [neg_div]

/-- Arc argument change in sector language: calibration
makes `t ↦ ψ (γ t) Z + t + 1/2` an argument lift of
`γ t - Z` in turns, for every interior-or-boundary point
`Z` the curve avoids. -/
theorem arc_change_eq_psi (u : UnitPair A k b s d T)
    {x y : ℝ} {Z : ℂ} (hZ : 0 ≤ k.ρ Z)
    (hne : ∀ t, A.γ t ≠ Z) :
    change (arcPath A x y Z)
      = 2 * π * ((k.ψ (A.γ y) Z + y) - (k.ψ (A.γ x) Z + x)) := by
  have hreads : Reads (arcPath A x y Z)
      (fun s : I => 2 * π * (k.ψ (A.γ (x + (s : ℝ) * (y - x))) Z
        + (x + (s : ℝ) * (y - x)) + 1 / 2)) := by
    refine ⟨?_, fun s => ?_⟩
    · have haff : Continuous fun s : I => x + (s : ℝ) * (y - x) := by
        fun_prop
      apply Continuous.mul continuous_const
      apply Continuous.add _ continuous_const
      apply Continuous.add _ haff
      simpa [Function.comp_def] using
        (continuous_psi_curve u hZ hne).comp haff
    set t : ℝ := x + (s : ℝ) * (y - x) with ht
    have hlift := k.lift (A.γ t) (mem_range_self t) Z hZ (hne t)
    have hparam : k.k.α (A.γ t) = Circle.exp (2 * π * t) :=
      u.calibrated.param t
    have hne' : A.γ t - Z ≠ 0 := sub_ne_zero.mpr (hne t)
    show Circle.exp (2 * π * (k.ψ (A.γ t) Z + t + 1 / 2))
        = bearing (arcPath A x y Z s)
    have harc : arcPath A x y Z s = A.γ t - Z := rfl
    rw [harc]
    have hexp : Circle.exp (2 * π * (k.ψ (A.γ t) Z + t + 1 / 2))
        = Circle.exp (2 * π * k.ψ (A.γ t) Z)
          * Circle.exp (2 * π * t) * Circle.exp π := by
      rw [show 2 * π * (k.ψ (A.γ t) Z + t + 1 / 2)
          = 2 * π * k.ψ (A.γ t) Z + 2 * π * t + π by ring,
        Circle.exp_add, Circle.exp_add]
    rw [hexp, hlift, hparam, div_mul_cancel]
    have hflip : bearing (Z - A.γ t)
        = Circle.exp π * bearing (A.γ t - Z) := by
      rw [show Z - A.γ t = -(A.γ t - Z) by ring]
      exact bearing_neg'' hne'
    rw [hflip, mul_comm (Circle.exp π) (bearing (A.γ t - Z)),
      mul_assoc, ← Circle.exp_add,
      show π + π = 2 * π by ring, Circle.exp_two_pi, mul_one]
  rw [hreads.eval]
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  rw [h1, h0]
  have hy' : x + 1 * (y - x) = y := by ring
  have hx' : x + 0 * (y - x) = x := by ring
  rw [hy', hx']
  ring

/-- **Exact formula at `P`.**  The pinch winding around `P`
is the `ψ`-excursion over the arc plus the parameter
length.  No contact position, pivot, or height data enters. -/
theorem pinchWind_eq_psi_add_P (u : UnitPair A k b s d T)
    {x y τx τy : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτy : τy ∈ Ioo (0 : ℝ) 1) :
    pinchWind A x y τx τy P
      = (k.ψ (A.γ y) P - k.ψ (A.γ x) P) + (y - x) := by
  obtain ⟨hP, -⟩ := u.interior
  unfold pinchWind
  rw [segReturn_change_P hτx hτy,
    arc_change_eq_psi u hP.le (fun t => (A.data.valid t).1)]
  have hπ : (2 : ℝ) * π ≠ 0 := by positivity
  field_simp
  ring

/-- **Exact formula at `P * R`.** -/
theorem pinchWind_eq_psi_add_PR (u : UnitPair A k b s d T)
    {x y τx τy : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτy : τy ∈ Ioo (0 : ℝ) 1) :
    pinchWind A x y τx τy (P * A.R)
      = (k.ψ (A.γ y) (P * A.R) - k.ψ (A.γ x) (P * A.R))
        + (y - x) := by
  obtain ⟨-, hPR⟩ := u.interior
  unfold pinchWind
  rw [segReturn_change_PR hτx hτy,
    arc_change_eq_psi u hPR.le (fun t => (A.data.valid t).2.1)]
  have hπ : (2 : ℝ) * π ≠ 0 := by positivity
  field_simp
  ring

/-- Threshold form: common winding `1` is exactly the
`ψ`-excursion `1 - (y - x)` over the arc.  This is the
quantity a coupling proof would have to control; the
package constrains it only modulo `1` at the endpoints. -/
theorem pinchWind_P_eq_one_iff (u : UnitPair A k b s d T)
    {x y τx τy : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτy : τy ∈ Ioo (0 : ℝ) 1) :
    pinchWind A x y τx τy P = 1
      ↔ k.ψ (A.γ y) P - k.ψ (A.γ x) P = 1 - (y - x) := by
  rw [pinchWind_eq_psi_add_P u hτx hτy]
  constructor <;> intro h <;> linarith

/-- Threshold form at `0`: common winding `0` is exactly
the `ψ`-excursion `-(y - x)`. -/
theorem pinchWind_P_eq_zero_iff (u : UnitPair A k b s d T)
    {x y τx τy : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτy : τy ∈ Ioo (0 : ℝ) 1) :
    pinchWind A x y τx τy P = 0
      ↔ k.ψ (A.γ y) P - k.ψ (A.γ x) P = -(y - x) := by
  rw [pinchWind_eq_psi_add_P u hτx hτy]
  constructor <;> intro h <;> linarith

/-- **Complementary sum.**  Pinch winding plus complementary
pinch winding is `1`, for arbitrary arc endpoints and
contact positions: calibration plus `ψ` being a point
function on the periodic curve.  No contact hypothesis. -/
theorem pinchWind_add_complementary_P
    (u : UnitPair A k b s d T) {x y τx τy : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτy : τy ∈ Ioo (0 : ℝ) 1) :
    pinchWind A x y τx τy P
      + pinchWind A y (x + 1) τy τx P = 1 := by
  rw [pinchWind_eq_psi_add_P u hτx hτy,
    pinchWind_eq_psi_add_P u hτy hτx,
    u.calibrated.periodic x]
  ring

/-- Complementary sum at `P * R`. -/
theorem pinchWind_add_complementary_PR
    (u : UnitPair A k b s d T) {x y τx τy : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτy : τy ∈ Ioo (0 : ℝ) 1) :
    pinchWind A x y τx τy (P * A.R)
      + pinchWind A y (x + 1) τy τx (P * A.R) = 1 := by
  rw [pinchWind_eq_psi_add_PR u hτx hτy,
    pinchWind_eq_psi_add_PR u hτy hτx,
    u.calibrated.periodic x]
  ring

/-- At same-level contacts the common winding is an integer,
equal at both predictions.  Existence of the pair is
pass 45; no `UnitPair` needed for integrality. -/
theorem exists_commonWind_int (A : Reading) :
    ∃ n : ℤ, ∃ u ∈ Ioo A.r A.c, ∃ v ∈ Ioo A.c (A.r + 1),
      ∃ τu ∈ Ioo (0 : ℝ) 1, ∃ τv ∈ Ioo (0 : ℝ) 1,
      A.γ u = segPoint A τu ∧ A.γ v = segPoint A τv ∧
      commonWind A u v τu τv = n ∧
      pinchWind A u v τu τv (P * A.R) = n := by
  obtain ⟨u, hu, v, hv, τu, hτu, τv, hτv, hγu, hγv, hdiff⟩ :=
    exists_pinchWindDiff_eq_zero A
  obtain ⟨n, hn⟩ := pinchWind_int hτu hτv hγu hγv (Or.inl rfl)
  refine ⟨n, u, hu, v, hv, τu, hτu, τv, hτv, hγu, hγv, hn, ?_⟩
  unfold pinchWindDiff at hdiff
  rw [hn] at hdiff
  linarith

/-- Same-level common winding plus complementary common
winding is `1`, under `UnitPair`. -/
theorem commonWind_add_complementary
    (u : UnitPair A k b s d T) {x y τx τy : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτy : τy ∈ Ioo (0 : ℝ) 1) :
    commonWind A x y τx τy
      + commonWind A y (x + 1) τy τx = 1 :=
  pinchWind_add_complementary_P u hτx hτy

/-- Embeddedness of the pinch loop, in the form the Jordan
bound would need: the arc meets the segment portion between
the contacts only at its endpoints.  Arc injectivity itself
is elementary from the `Reading`; the winding bound for an
embedded loop is the Jordan content. -/
def PinchLoopEmbedded (A : Reading) (x y τx τy : ℝ) : Prop :=
  ∀ t ∈ Icc x y, ∀ τ ∈ Icc (min τx τy) (max τx τy),
    A.γ t = segPoint A τ → t = x ∨ t = y

/-- **Named Jordan hypothesis.**  An embedded pinch loop has
winding in `{-1, 0, 1}` around `P`.  This is Jordan-curve
winding for an embedded loop; neither Mathlib nor the repo
supplies it, and the package does not state it.  A non-simple
spiral with total winding `1` has pinch winding `2`
(float script), so the bound is not a consequence of the
complementary sum alone. -/
def PinchJordanBound (A : Reading) : Prop :=
  ∀ x y τx τy : ℝ, PinchLoopEmbedded A x y τx τy →
    pinchWind A x y τx τy P = -1
      ∨ pinchWind A x y τx τy P = 0
      ∨ pinchWind A x y τx τy P = 1

/-- Conditional dichotomy: granting the Jordan bound, both
loops embedded forces `(w, w') = (1, 0)` or `(0, 1)`.  Which
alternative holds is pocket position, not determined here. -/
theorem commonWind_dichotomy_of_jordanBound
    (u : UnitPair A k b s d T) (hJ : PinchJordanBound A)
    {x y τx τy : ℝ}
    (hτx : τx ∈ Ioo (0 : ℝ) 1) (hτy : τy ∈ Ioo (0 : ℝ) 1)
    (hemb : PinchLoopEmbedded A x y τx τy)
    (hemb' : PinchLoopEmbedded A y (x + 1) τy τx) :
    (commonWind A x y τx τy = 1
        ∧ commonWind A y (x + 1) τy τx = 0)
      ∨ (commonWind A x y τx τy = 0
        ∧ commonWind A y (x + 1) τy τx = 1) := by
  have hsum : commonWind A x y τx τy
      + commonWind A y (x + 1) τy τx = 1 :=
    commonWind_add_complementary u hτx hτy
  have h1 : commonWind A x y τx τy = -1
      ∨ commonWind A x y τx τy = 0
      ∨ commonWind A x y τx τy = 1 := hJ x y τx τy hemb
  have h2 : commonWind A y (x + 1) τy τx = -1
      ∨ commonWind A y (x + 1) τy τx = 0
      ∨ commonWind A y (x + 1) τy τx = 1 :=
    hJ y (x + 1) τy τx hemb'
  rcases h1 with h | h | h <;> rcases h2 with h' | h' | h' <;>
    rw [h, h'] at hsum ⊢ <;>
    norm_num at hsum ⊢

/-- **Height blindness, concretely.**  In a genuine
`UnitPair` package, rescaling `ρ` makes the wall height
smaller than any prescribed `ε > 0` with the same parent
locus, while the common winding and its `ψ` formula are
unchanged.  No quantitative height coupling to `w` exists. -/
theorem commonWind_height_blind (u : UnitPair A k b s d T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k' : Sectors A.γ, UnitPair A k' b s d T ∧
      parentLocus k' = parentLocus k ∧
      WallSlice.height k' (b, A.c, d) < ε ∧
      ∀ x y τx τy : ℝ, τx ∈ Ioo (0 : ℝ) 1 →
        τy ∈ Ioo (0 : ℝ) 1 →
        commonWind A x y τx τy
          = (k'.ψ (A.γ y) P - k'.ψ (A.γ x) P) + (y - x) := by
  obtain ⟨k', hu', hlocus, hheight⟩ :=
    height_sectorsScaleConst_lt u hε
  exact ⟨k', hu', hlocus, hheight,
    fun x y τx τy hτx hτy =>
      pinchWind_eq_psi_add_P hu' hτx hτy⟩

/-- **Abstract independence.**  The folded arc of pass 19 --
compact, preconnected, ordered, sign-incoherent, height/leg
floors `1` -- is compatible with an assigned loop of winding
`0` around `P` and with one of winding `1`.  Triple-space
formalism plus floors plus incoherence does not determine
the common winding; coupling must use `γ`-linkage between
the joining family and `ψ`-excursion on the contact arc,
which no package hypothesis states.  The loop is assigned
data, as in the abstract phase models of earlier passes. -/
theorem abstract_commonWind_incoherent :
    ∀ n : ℤ, n = 0 ∨ n = 1 →
      ∃ T : Set Triple, ∃ ξ : I → ℂ,
        IsCompact T ∧ IsPreconnected T ∧
        ¬ SignCoherent T 0 ∧
        (∀ t ∈ T, t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
          t.2.1 < t.2.2 + 1) ∧
        (∃ h ℓ : Triple → ℝ, Continuous h ∧ Continuous ℓ ∧
          ∀ t ∈ T, 1 ≤ h t ∧ 1 ≤ ℓ t) ∧
        loopWind ξ P = n := by
  intro n hn
  obtain ⟨T, hcomp, hpre, hinc, hord, -, -, hfloor⟩ :=
    abstract_protected_incoherent
  rcases hn with rfl | rfl
  · refine ⟨T, fun _ => P + 1, hcomp, hpre, hinc, hord,
      hfloor, ?_⟩
    unfold loopWind
    have h : (fun s : I => P + 1 - P) = fun _ => (1 : ℂ) := by
      funext s
      simp
    rw [h, change_const]
    simp
  · refine ⟨T, fun s : I => P + (Circle.exp (2 * π * (s : ℝ)) : ℂ),
      hcomp, hpre, hinc, hord, hfloor, ?_⟩
    unfold loopWind
    have hreads : Reads
        (fun s : I => P + (Circle.exp (2 * π * (s : ℝ)) : ℂ) - P)
        (fun s : I => 2 * π * (s : ℝ)) := by
      refine ⟨continuous_const.mul continuous_subtype_val,
        fun s => ?_⟩
      have hsub : P + (Circle.exp (2 * π * (s : ℝ)) : ℂ) - P
          = (Circle.exp (2 * π * (s : ℝ)) : ℂ) := by ring
      show Circle.exp (2 * π * (s : ℝ))
          = bearing (P + (Circle.exp (2 * π * (s : ℝ)) : ℂ) - P)
      rw [hsub]
      apply Circle.ext
      rw [PinchLoopLinking.coe_bearing'
        (by simp : (Circle.exp (2 * π * (s : ℝ)) : ℂ) ≠ 0),
        Circle.norm_coe]
      simp
    rw [hreads.eval]
    have hπ : (2 : ℝ) * π ≠ 0 := by positivity
    field_simp

end SquarePeg.CommonWinding
