import SquarePeg.EncounterPhysical

/-!
# A single pair of angular sheets and two genuine segment hits

The closing hypotheses are the barrier between the two prescribed
end projections, the second triangle chart, and the pointwise angle
calibrations. The location parameter is never an endpoint, even at
relative scale one.
-/
noncomputable section
namespace SquarePeg.Encounter.Frame
open Real Set
open scoped unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ}
  (F : Frame Γ K) {H : Set (ℝ × ℝ)}

def Interlaced (p : ↥F.live × I) :=
  F.b p.1 < F.mark p ∧ F.mark p < F.c p.1 ∧
    ∃ s ∈ Ioo (F.c p.1) (F.d p.1), F.Rotated p s

def relative (p : ↥F.live × I) :=
  dist (Γ (F.mark p)) (Γ (F.d p.1)) / dist (Γ (F.b p.1)) (Γ (F.d p.1))

namespace Calibrated
variable {F} (d : F.Calibrated H)

theorem actual (s : Second Γ H) (x : d.readings.band) : F.Interlaced x.val := by
  have h := d.readings.proper x
  exact F.strict_order s x.val.property h.1 h.2

/-- The sign determining the half-band is fixed on this whole fiber. -/
theorem half_hits {n : ℤ × ℤ} (x : d.readings.fiber n)
    (h : if 0 ≤ n.1 then F.relative x.val.val.val ≤ 1 else 1 ≤ F.relative x.val.val.val) :
    F.TwoMarks x.val.val.val := by
  have e : ⌊d.readings.b x.val.val⌋ = n.1 := congrArg Prod.fst x.property
  have ne := (d.readings.off x.val 0).1
  rw [Int.cast_zero] at ne
  apply F.original
  apply d.two_arcs x.val
  have eq : F.relative x.val.val.val = ‖F.R x.val.val.val‖ := (F.leg_eq _).symm
  rw [eq] at h
  split at h
  · rename_i k
    have m := Int.floor_le (d.readings.b x.val.val)
    rw [e] at m
    exact .inl ⟨lt_of_le_of_ne ((Int.cast_nonneg.mpr k).trans m) ne.symm,h⟩
  · rename_i k
    have m := Int.lt_floor_add_one (d.readings.b x.val.val)
    rw [e] at m
    have b : n.1 ≤ -1 := by omega
    have c : (n.1:ℝ) ≤ -1 := by exact_mod_cast b
    exact .inr ⟨by linarith,h⟩

variable [CompactSpace K] [PreconnectedSpace ↥F.live]

theorem scales (e : F.Ends H) (s : Second Γ H) :
    ∃ n : ℤ × ℤ, ∀ q : ↥(d.readings.fiber n) → ℝ, Continuous q →
      (∀ x, q x ∈ Icc (√2/2) (√2)) →
      ∃ x : d.readings.fiber n, F.Interlaced x.val.val.val ∧
        F.relative x.val.val.val = q x ∧
        ((if 0 ≤ n.1 then q x ≤ 1 else 1 ≤ q x) → F.TwoMarks x.val.val.val) := by
  obtain ⟨n,k⟩ := d.readings.match_target (F.upper_spans e s)
  refine ⟨n,fun q cq hq => ?_⟩
  have a : 0 < √2 := by positivity
  obtain ⟨x,hx⟩ := k (fun x => q x / √2) (cq.div_const _) (fun x =>
    ⟨(le_div_iff₀ a).mpr (by linarith [(hq x).1]),(div_le_one a).mpr (hq x).2⟩)
  have eq : F.relative x.val.val.val = q x := by
    change dist _ _ / dist _ _ = _
    rw [← F.leg_eq, F.ratio x.val.val,hx,mul_div_cancel₀ _ a.ne']
  exact ⟨x,d.actual s x.val,eq,fun k => d.half_hits x (by rwa [eq])⟩

/-- The unit member is proper and the two actual open-arc contacts are
on its own open missing-point segment. -/
theorem unit_pair (e : F.Ends H) (s : Second Γ H) (d : F.Calibrated H) :
    ∃ x : F.upper H, F.Interlaced x.val ∧ F.relative x.val = 1 ∧ F.TwoMarks x.val := by
  obtain ⟨n,k⟩ := d.scales e s
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have m : (1:ℝ) ∈ Icc (√2/2) (√2) := by
    constructor <;> nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨x,h,u,c⟩ := k (fun _ => 1) continuous_const (fun _ => m)
  exact ⟨x.val.val,h,u,c (by simp)⟩

end Calibrated
end SquarePeg.Encounter.Frame
