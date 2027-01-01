import SquarePeg.SupportLabel

/-!
# Acute collinear label transfer

The obtuse wall `θ = π` is excluded modulo label/loop hypotheses
(`SquarePeg.SupportLabel`, PRs #322–#323): support forces the
observer onto the supporting line and the label vanishes.  The
acute wall `θ = 0` is different — the exact 73-vertex escape
(`docs/acute-angle-zero-escape.md`, PR #320) has genuine
parallelograms with all exact labels approaching a same-ray
collinear wall, and the labels `p`, `r`, `k` keep genuine limits
because the observer `Y` stays strictly beyond both chord
endpoints.  Geometry alone cannot exclude this wall
(`same_ray_sum_norm_gt`); what the paper needs next is *label
transfer*: the winding label of an arc-plus-chord loop about an
observer does not change while the observer moves without
crossing the loop, so a genuine label computed before the wall
is the label at the wall, provided the observer path avoids the
loop throughout.

Pass criteria, stated in advance.  Close: observer-path label
transfer proved in `Mirror.change` language, plus the acute-wall
order facts (observer strictly beyond both leg endpoints, on
neither leg chord) that make the transfer applicable to the
`p`/`r` loops.  Kill: transfer false as stated, or the label
hypothesis circular/square-strength.  Conditional: construction
and nonvanishing of the genuine labels, and avoidance of the
actual arc-plus-chord loops by the observer path in a genuine
family, remain paper input.  Outcome: close as stated,
conditional beyond it.

Sharpness: transfer fails if the observer crosses the loop —
the unit circle loop has label `2π` about the origin and label
`0` about an exterior observer, so avoidance is essential, not
a technicality.  This is exactly the acute escape mechanism:
labels survive the wall because the observer never crosses.

C4/ROOT and the unrestricted conjecture remain open; no square
is forced here.
-/

noncomputable section
namespace SquarePeg.AcuteLabel
open Mirror AlignedIncidence
open scoped unitInterval

/-- The argument change of a loop avoiding the origin is an
integer multiple of `2π`: the winding label is quantized. -/
theorem change_loop_eq_two_pi_mul_int {u : I → ℂ}
    (hu : Clear u) (hloop : u 1 = u 0) :
    ∃ k : ℤ, change u = 2 * Real.pi * k := by
  have hexp : Circle.exp (change u) = 1 := by
    rw [hu.exp, hloop]
    simp
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hexp
  exact ⟨k, hk.trans (mul_comm _ _)⟩

/-- A continuous integer-multiple-of-`2π`-valued function on the
interval is constant: quantization plus continuity. -/
theorem eq_of_continuous_forall_exp_eq_one {D : I → ℝ}
    (hD : Continuous D)
    (hexp : ∀ t, Circle.exp (D t) = 1) :
    D 1 = D 0 := by
  by_contra hne
  -- `|D t - D 0| / (2π)` is a continuous nonnegative integer
  -- starting at `0`; if it ends positive it takes value `1/2`.
  set g : I → ℝ := fun t => |D t - D 0| / (2 * Real.pi) with hg
  have hgcont : Continuous g :=
    ((hD.sub continuous_const).abs).div_const _
  have hgint : ∀ t, ∃ n : ℤ, g t = n := by
    intro t
    have h1 : Circle.exp (D t - D 0) = 1 := by
      rw [Circle.exp_sub, hexp t, hexp 0, div_one]
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1
    refine ⟨|n|, ?_⟩
    rw [hg]
    simp only
    rw [hn]
    have hpi : (0:ℝ) < 2 * Real.pi := by positivity
    field_simp [abs_mul, abs_of_pos hpi, Int.cast_abs]
  have hg0 : g 0 = 0 := by simp [hg]
  have hg1 : 0 < g 1 := by
    rw [hg]
    simp only
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
  have hge : 1 ≤ g 1 := by
    rcases le_or_lt 1 (g 1) with h | hlt
    · exact h
    · obtain ⟨n, hn⟩ := hgint 1
      have h1 : (0:ℝ) < n := by rw [← hn]; exact hg1
      have h2 : (n:ℝ) < 1 := by rw [← hn]; exact hlt
      have hn0 : 0 < n := by exact_mod_cast h1
      have hn1 : n < 1 := by exact_mod_cast h2
      omega
  obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ (0 : I)) (Set.mem_univ (1 : I)) hgcont.continuousOn
    (show (1/2 : ℝ) ∈ Set.Icc (g 0) (g 1) by
      rw [hg0]; constructor <;> linarith)
  obtain ⟨n, hn⟩ := hgint t
  rw [ht] at hn
  have h1 : (0:ℝ) < n := by rw [← hn]; norm_num
  have h2 : (n:ℝ) < 1 := by rw [← hn]; norm_num
  have : 0 < n := by exact_mod_cast h1
  have : n < 1 := by exact_mod_cast h2
  omega

/-- **Label transfer along an observer path.**  The winding
label of a loop `w` about an observer moving along a continuous
path `Y` is constant, provided the observer never meets the
loop.  This is the transfer the acute wall needs: a genuine
label computed for a noncollinear configuration equals the
label at the collinear wall whenever the observer path from one
to the other avoids the arc-plus-chord loop. -/
theorem label_transfer_of_observer_path {w Y : I → ℂ}
    (hw : Continuous w) (hloop : w 1 = w 0) (hY : Continuous Y)
    (havoid : ∀ s t, w s ≠ Y t) :
    change (fun s => w s - Y 1) = change (fun s => w s - Y 0) := by
  set D : I → ℝ := fun t => change (fun s => w s - Y t) with hD
  have hDcont : Continuous D := by
    apply change_cont (f := fun z : I × I => w z.2 - Y z.1)
    · exact (hw.comp continuous_snd).sub (hY.comp continuous_fst)
    · intro z
      exact sub_ne_zero.mpr (havoid z.2 z.1)
  have hexp : ∀ t, Circle.exp (D t) = 1 := by
    intro t
    obtain ⟨k, hk⟩ := change_loop_eq_two_pi_mul_int
      (u := fun s => w s - Y t)
      ⟨hw.sub continuous_const,
        fun s => sub_ne_zero.mpr (havoid s t)⟩
      (by simp only [hloop])
    rw [hD]
    simp only
    rw [hk]
    exact Circle.exp_eq_one.mpr ⟨k, mul_comm _ _⟩
  exact eq_of_continuous_forall_exp_eq_one hDcont hexp

/-- Nonvanishing transfers too: a genuine nonzero label at one
end of an avoiding observer path is nonzero at the other end.
In particular a label that is genuine before the acute wall
cannot become zero at the wall unless the observer crosses the
loop on the way. -/
theorem label_ne_zero_transfer {w Y : I → ℂ}
    (hw : Continuous w) (hloop : w 1 = w 0) (hY : Continuous Y)
    (havoid : ∀ s t, w s ≠ Y t)
    (hlabel : change (fun s => w s - Y 0) ≠ 0) :
    change (fun s => w s - Y 1) ≠ 0 := by
  rw [label_transfer_of_observer_path hw hloop hY havoid]
  exact hlabel

/-- Acute-wall order: at the same-ray wall `v = t • u`, `t > 0`,
the fourth vertex `Y = P + u + v` lies strictly beyond both leg
endpoints `R = P + u` and `Z = P + v` on the ray from `P`, and
on neither leg chord `segment P R` nor `segment P Z`.  Hence
the chords closing the `p`/`r` loops avoid their observer `Y`
at the wall itself — the labels stay genuine, unlike at the
obtuse wall. -/
theorem acute_wall_observer_beyond_chords {P u v : ℂ} {t : ℝ}
    (ht : 0 < t) (hu : u ≠ 0) (hv : v = (t : ℂ) * u) :
    P + u + v ∉ segment ℝ P (P + u) ∧
    P + u + v ∉ segment ℝ P (P + v) ∧
    ‖u‖ < ‖u + v‖ ∧ ‖v‖ < ‖u + v‖ := by
  have hY : u + v = ((1 + t : ℝ) : ℂ) * u := by
    rw [hv]; push_cast; ring
  have hnormY : ‖u + v‖ = (1 + t) * ‖u‖ := by
    rw [hY, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0:ℝ) < 1 + t)]
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnormv : ‖v‖ = t * ‖u‖ := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
  have hgt1 : ‖u‖ < ‖u + v‖ := by rw [hnormY]; nlinarith
  have hgt2 : ‖v‖ < ‖u + v‖ := by rw [hnormY, hnormv]; nlinarith
  refine ⟨?_, ?_, hgt1, hgt2⟩
  · intro hmem
    have hsub : segment ℝ P (P + u) ⊆ Metric.closedBall P ‖u‖ :=
      (convex_closedBall P ‖u‖).segment_subset
      (by simp [Metric.mem_closedBall]) (by
        simp [Metric.mem_closedBall, dist_eq_norm])
    have := hsub hmem
    simp only [Metric.mem_closedBall, dist_eq_norm] at this
    have hYdist : P + u + v - P = u + v := by ring
    rw [hYdist] at this
    linarith
  · intro hmem
    have hsub : segment ℝ P (P + v) ⊆ Metric.closedBall P ‖v‖ :=
      (convex_closedBall P ‖v‖).segment_subset
      (by simp [Metric.mem_closedBall]) (by
        simp [Metric.mem_closedBall, dist_eq_norm])
    have := hsub hmem
    simp only [Metric.mem_closedBall, dist_eq_norm] at this
    have hYdist : P + u + v - P = u + v := by ring
    rw [hYdist] at this
    linarith

/-- Sharpness: avoidance is essential.  The unit circle loop has
label `2π` about the origin and label `0` about the exterior
observer `2` (half-plane obstruction after rotation), so no
transfer holds across a crossing.  The acute escape survives
precisely because its observer path does not cross. -/
theorem label_transfer_avoidance_sharp :
    change (fun s : I => (Circle.exp (2 * Real.pi * s) : ℂ) - 0) =
        2 * Real.pi ∧
    change (fun s : I => (Circle.exp (2 * Real.pi * s) : ℂ) - 2) = 0 := by
  constructor
  · simp only [sub_zero]
    exact SupportLabel.change_exp_loop
  · -- loop lies in `{z | 0 ≤ (I * (z - 2)).im}`? No: use
    -- half-plane `{z | (z - 2).re ≤ 0}` via rotation `e = -I`:
    -- `((-I) * (z - 2)).im = -(z - 2).re ≥ 0` since `z.re ≤ 1`.
    apply SupportLabel.support_label_eq_zero (e := -Complex.I)
      (Y := 2)
    · simp
    · exact (Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtype_val)).subtype_val
    · simp
    · intro s
      intro hEq
      have hre : ((Circle.exp (2 * Real.pi * s) : ℂ)).re = 2 := by
        rw [hEq]; simp
      have hle : ((Circle.exp (2 * Real.pi * s) : ℂ)).re ≤ 1 := by
        have h := Complex.abs_re_le_norm (Circle.exp (2 * Real.pi * s) : ℂ)
        simp only [Circle.norm_coe] at h
        exact le_trans (le_abs_self _) h
      linarith
    · intro s
      have hle : ((Circle.exp (2 * Real.pi * s) : ℂ)).re ≤ 1 := by
        have h := Complex.abs_re_le_norm (Circle.exp (2 * Real.pi * s) : ℂ)
        simp only [Circle.norm_coe] at h
        exact le_trans (le_abs_self _) h
      have hcalc : (-Complex.I *
            ((Circle.exp (2 * Real.pi * s) : ℂ) - 2)).im
          = 2 - ((Circle.exp (2 * Real.pi * s) : ℂ)).re := by
        simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]
      rw [hcalc]
      linarith

end SquarePeg.AcuteLabel
