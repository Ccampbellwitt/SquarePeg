import SquarePeg.EncounterSize

/-!
# An exact-scale alternative for the two triangles

One pair of sheets works simultaneously for every intermediate
relative side length. Escape retains the exact prescribed ratio.
The continuum branch asks only for connectedness of configurations.
-/
noncomputable section
namespace SquarePeg.Encounter.Frame.Calibrated
open Set Real

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} {F : Frame Γ K}
    {H : Set (ℝ × ℝ)} (d : F.Calibrated H) (n : ℤ × ℤ)

def scale (x : d.readings.fiber n) := F.relative x.val.val.val

theorem scale_eq (x : d.readings.fiber n) :
    d.scale n x = √2 * ‖F.z x.val.val‖ :=
  (F.leg_eq x.val.val.val).symm.trans (F.ratio x.val.val)

theorem cscale : Continuous (d.scale n) := by
  rw [funext (d.scale_eq n)]
  exact continuous_const.mul (d.readings.cz.norm.comp
    (continuous_subtype_val.comp continuous_subtype_val))

theorem has_marks (s : Second Γ H) (x : d.readings.fiber n)
    (h : favorable n (d.scale n x)) :
    F.Interlaced x.val.val.val ∧ F.TwoMarks x.val.val.val :=
  ⟨d.actual s x.val,d.half_hits x h.2⟩

variable [CompactSpace K] [PreconnectedSpace ↥F.live]

theorem exact_alternative (e : F.Ends H) (s : Second Γ H) :
    ∃ n : ℤ × ℤ, ∀ t ∈ Ioo (√2/2) (√2),
      (∀ ε > 0, ∃ x, d.scale n x = t ∧ d.size n x < ε) ∨
      ∃ S : Set ↥(d.readings.fiber n), IsCompact S ∧ IsConnected S ∧
        t ∈ interior (d.scale n '' S) := by
  obtain ⟨m,k⟩ := d.readings.fixed (F.upper_spans e s)
  refine ⟨m,fun t ht => k.escape_or_cross (d.cscale m) (d.csize m)
    (d.superlevels m s) ht.1 ht.2 ?_ ?_⟩
  · intro x hx
    rw [d.scale_eq,hx]
    ring
  · intro x hx
    rw [d.scale_eq,hx,mul_one]

/-- At the unit ratio, either an entire compact continuum reaches
both sides, or both marked triangles persist at arbitrarily small
equal physical leg lengths. -/
theorem unit_alternative (e : F.Ends H) (s : Second Γ H) :
    ∃ n : ℤ × ℤ,
      (∀ ε > 0, ∃ x, d.scale n x = 1 ∧ d.size n x < ε ∧
        F.Interlaced x.val.val.val ∧ F.TwoMarks x.val.val.val) ∨
      ∃ S : Set ↥(d.readings.fiber n), IsCompact S ∧ IsConnected S ∧
        1 ∈ interior (d.scale n '' S) := by
  have k := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have m : (1:ℝ) ∈ Ioo (√2/2) (√2) := by
    constructor <;> nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨j,h⟩ := d.exact_alternative e s
  refine ⟨j,(h _ m).imp_left ?_⟩
  intro a ε b
  obtain ⟨x,u,v⟩ := a ε b
  refine ⟨x,u,v,d.has_marks j s x ?_⟩
  rw [u]
  exact ⟨Ioo_subset_Icc_self m,by simp⟩

end SquarePeg.Encounter.Frame.Calibrated
