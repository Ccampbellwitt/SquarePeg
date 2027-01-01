import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Exceptional unit winding and common support A

The D-side/C-side actual-contact transfers
(`docs/actual-contact-D-side-parity.md`,
`docs/actual-contact-C-side-parity.md`,
`docs/actual-contact-C-ray-fibers.md`, PRs #319–#320) reduce the
cross-aspect problem, on paper, to two named leftovers:

* *common support A*: the unique odd D-side support and the correct
  C-side odd support may coincide at `A` for both aspect signs, in
  which case every derived parity relation is satisfied with all
  reversed-order ("ghost") degrees even and no global recut; and
* *exceptional unit winding* `k = 1`: at marker level `m = k` the
  wrong-order sector carries genuine complementary winding
  `G = 1 - k`, which protects the sector exactly when `k ≠ 1`.
  At `k = 1` the wrong sector has `G = 0` and need not protect
  against support escape or remote-marker collapse.

This module machine-checks the scalar parity/winding algebra of
that reduction, and — the honest point — an abstract countermodel
showing the parity relations alone cannot force a recut trigger or
an actual contact across unit aspect.  Geometry (degree balance,
fiber parity, label construction) remains paper input; what is
proved here is exactly what the paper's equations imply and what
they provably do not.

Pass criteria, stated in advance.  Close: common-support
uniqueness, ghost parity, the `k = 1` exceptionality equivalence,
and unit fiber levels formalized, plus a countermodel to
"parity relations ⇒ recut trigger".  Kill: the exceptional case
is not actually exceptional (some relation forces `G ≠ 0` or a
ghost odd at common `A`), or the hypotheses are circular.
Conditional: every geometric input (compact-band degree balance,
complete ray-fiber parity, genuine label construction) stays
paper-level.

C4/ROOT and the unrestricted conjecture remain open; no square
is forced here, and no actual aspect crossing is claimed.
-/

namespace SquarePeg.ExceptionalUnitWinding

/-- Exactly one of two mod-two endpoint degrees summing to `1`
is odd: the common D-side support is unique. -/
theorem common_support_unique (a b : ZMod 2) (h : a + b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- D-side transfer: both aspect signs have the same endpoint
degrees, equal to the predicted-row degrees, and exactly one
support is odd — the same support for both signs. -/
theorem aspect_signs_share_support
    (eAp eAm eBp eBm dA dB : ZMod 2)
    (hAp : eAp = dA) (hAm : eAm = dA)
    (hBp : eBp = dB) (hBm : eBm = dB)
    (hsum : dA + dB = 1) :
    eAp = eAm ∧ eBp = eBm ∧
      ((eAp = 1 ∧ eBp = 0) ∨ (eAp = 0 ∧ eBp = 1)) := by
  rw [hAp, hAm, hBp, hBm]
  exact ⟨rfl, rfl, common_support_unique dA dB hsum⟩

/-- Ghost parity from the C-side contact-order transfer:
`e_A + g_A = 1`, `e_B + g_B = 0`, `e_A + e_B = 1` force
`g_A = g_B = e_B`. -/
theorem ghost_parity (eA eB gA gB : ZMod 2)
    (hA : eA + gA = 1) (hB : eB + gB = 0) (hsum : eA + eB = 1) :
    gA = gB ∧ gA = eB := by
  fin_cases eA <;> fin_cases eB <;> fin_cases gA <;> fin_cases gB <;>
    simp_all

/-- Common support `A` on the C side (`e_A = 1`, `e_B = 0`) makes
both ghost degrees even: no reversed-order recut trigger. -/
theorem common_A_ghosts_even (eA eB gA gB : ZMod 2)
    (hA : eA + gA = 1) (hB : eB + gB = 0) (hsum : eA + eB = 1)
    (hcommon : eA = 1) :
    gA = 0 ∧ gB = 0 := by
  obtain ⟨h1, h2⟩ := ghost_parity eA eB gA gB hA hB hsum
  fin_cases eA <;> fin_cases eB <;> simp_all

/-- Differing C-side endpoint (`e_B = 1`) makes both ghosts odd:
the wrong-order global recut trigger fires. -/
theorem differing_endpoint_ghosts_odd (eA eB gA gB : ZMod 2)
    (hA : eA + gA = 1) (hB : eB + gB = 0) (hsum : eA + eB = 1)
    (hdiff : eB = 1) :
    gA = 1 ∧ gB = 1 := by
  obtain ⟨h1, h2⟩ := ghost_parity eA eB gA gB hA hB hsum
  rw [hdiff] at h2
  exact ⟨h2, h1.symm.trans h2⟩

/-- The wrong-order complementary winding at marker level `m = k`
is `G = 1 - k`; it is nonzero exactly away from unit winding.
`k = 1` is genuinely exceptional, not a bookkeeping artifact. -/
theorem wrong_sector_label_ne_zero_iff (k : ℤ) :
    (1 - k ≠ 0) ↔ k ≠ 1 := by
  constructor <;> intro h <;> omega

/-- Away from `k ∈ {0, 1}` both order sectors at level `m = k`
carry nonzero genuine labels (`k` correct, `1 - k` wrong), so
both are protected.  At `k = 1` only the correct sector is. -/
theorem both_sectors_protected_of_ne {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    k ≠ 0 ∧ 1 - k ≠ 0 :=
  ⟨hk0, (wrong_sector_label_ne_zero_iff k).mpr hk1⟩

theorem unit_winding_wrong_sector_unprotected :
    (1 : ℤ) ≠ 0 ∧ 1 - (1 : ℤ) = 0 :=
  ⟨one_ne_zero, by norm_num⟩

/-- Complete C-ray fiber parity at support `A` is
`[m = k] XOR [m = 0]`; for `k ≠ 0` both levels `m = 0` and
`m = k` are unit (odd), including the exceptional `k = 1`. -/
theorem unit_fiber_levels {k : ℤ} (hk : k ≠ 0) :
    (if (0 : ℤ) = k then (1 : ZMod 2) else 0) +
        (if (0 : ℤ) = 0 then 1 else 0) = 1 ∧
      (if k = k then (1 : ZMod 2) else 0) +
        (if k = 0 then 1 else 0) = 1 := by
  simp [hk, Ne.symm hk]

/-- Sharpness / obstruction: the full set of derived parity
relations is satisfiable with common support `A` on both sides,
both ghosts even, exceptional unit winding `k = 1`, and equal
aspect-sign degrees — with no recut trigger.  Hence parity
algebra alone cannot force a global recut or an actual contact
across unit aspect; new geometric input is necessary, exactly
as the paper states.  Values: D degrees `(1, 0)` both signs,
C correct degrees `(1, 0)`, ghosts `(0, 0)`, `k = 1`. -/
theorem parity_countermodel_no_recut_trigger :
    ∃ dA dB eAp eAm eBp eBm eA eB gA gB : ZMod 2, ∃ k : ℤ,
      eAp = dA ∧ eAm = dA ∧ eBp = dB ∧ eBm = dB ∧ dA + dB = 1 ∧
      eA + gA = 1 ∧ eB + gB = 0 ∧ eA + eB = 1 ∧
      eA = 1 ∧ dA = 1 ∧ k = 1 ∧
      gA = 0 ∧ gB = 0 ∧ 1 - k = 0 := by
  exact ⟨1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num⟩

end SquarePeg.ExceptionalUnitWinding
