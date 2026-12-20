import SquarePeg.EncounterCutoff

/-! The second acute mark on the same curve, with the same right vertex. -/
noncomputable section
namespace SquarePeg.Encounter
open Set
open scoped unitInterval

/-- Shifted DB projection of the second family. Relative closedness
only concerns pairs in the open strip. -/
structure Second (Γ : ℝ → ℂ) (H : Set (ℝ × ℝ)) : Prop where
  closed : closure H ∩ strip ⊆ H
  genuine : ∀ d r, (d,r+1) ∈ H → ∃ s ∈ Ioo r d,
    Γ s - Γ d = Complex.I * (Γ r - Γ d)

namespace Frame
variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} (F : Frame Γ K)

def mark (p : ↥F.live × I) := F.r (inc F.live p)

theorem cmark : Continuous F.mark := F.cr.comp (embedding F.live).continuous

theorem middle (p : ↥F.live × I) : F.mark p ∈ Icc (F.b p.1) (F.c p.1) :=
  F.inside (inc F.live p)

theorem turn_bound (p : ↥F.live × I) :
    F.mark p < F.d p.1 ∧ F.d p.1 < F.mark p + 1 := by
  exact ⟨(F.middle p).2.trans_lt (F.order p.1.property).2,
    p.1.property.2.trans_le (add_le_add_right (F.middle p).1 _)⟩

theorem strict (p : ↥F.live × I) (lo : 0 < p.2) (hi : p.2 < 1) :
    F.b p.1 < F.mark p ∧ F.mark p < F.c p.1 := by
  have a : (0:ℝ) < p.2 := lo
  have b : (p.2:ℝ) < 1 := hi
  have k := sub_pos.mpr (F.order p.1.property).1
  change F.b p.1 < F.b p.1 + (p.2:ℝ) * (F.c p.1 - F.b p.1) ∧
    F.b p.1 + (p.2:ℝ) * (F.c p.1 - F.b p.1) < F.c p.1
  constructor <;> linarith [mul_pos a k,mul_lt_of_lt_one_left k b]

def s (p : ↥F.live × I) (v : I) := F.mark p + (v:ℝ)*(F.d p.1 - F.mark p)

theorem cs : Continuous (fun z : (↥F.live × I) × I => F.s z.1 z.2) :=
  (F.cmark.comp continuous_fst).add ((continuous_subtype_val.comp continuous_snd).mul
    ((F.cd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).sub
      (F.cmark.comp continuous_fst)))

theorem after (p : ↥F.live × I) (v : I) : F.s p v ∈ Icc (F.mark p) (F.d p.1) := by
  have h := sub_nonneg.mpr (F.turn_bound p).1.le
  unfold s
  exact ⟨le_add_of_nonneg_right (mul_nonneg v.property.1 h),
    by linarith [mul_le_of_le_one_left h v.property.2]⟩

theorem exists_s (p : ↥F.live × I) {u} (hu : u ∈ Ioo (F.mark p) (F.d p.1)) :
    ∃ v, F.s p v = u := by
  have h := sub_pos.mpr (F.turn_bound p).1
  refine ⟨⟨(u - F.mark p)/(F.d p.1 - F.mark p),
    div_nonneg (sub_nonneg.mpr hu.1.le) h.le,(div_le_one h).mpr (by linarith [hu.2])⟩,?_⟩
  simp only [s,div_mul_cancel₀ _ h.ne',add_sub_cancel]

def Rotated (p : ↥F.live × I) (u : ℝ) :=
  Γ u - Γ (F.d p.1) = Complex.I * (Γ (F.mark p) - Γ (F.d p.1))

theorem unique {p : ↥F.live × I} {u v} (m : u ∈ Icc (F.mark p) (F.d p.1))
    (n : v ∈ Icc (F.mark p) (F.d p.1)) (a : F.Rotated p u) (b : F.Rotated p v) :
    u = v := by
  apply F.inj _ _ (by linarith [(F.turn_bound p).2] : F.d p.1 - F.mark p < 1) m n
  exact sub_left_inj.mp (a.trans b.symm)

theorem at_start {p : ↥F.live × I} (h : F.Rotated p (F.c p.1)) : p.2 = 0 := by
  have eq := mul_left_cancel₀ Complex.I_ne_zero (h.symm.trans (F.rot p.1))
  have k := (F.order p.1.property).2
  have u := p.1.property.2
  have m : F.mark p = F.b p.1 :=
    F.inj _ _ (by linarith : F.c p.1 - F.b p.1 < 1)
      (F.middle p) (left_mem_Icc.mpr (F.bc p.1)) (sub_left_inj.mp eq)
  change F.b p.1 + (p.2:ℝ) * (F.c p.1 - F.b p.1) = F.b p.1 at m
  exact Subtype.ext ((mul_eq_zero.mp (add_eq_left.mp m)).resolve_right
    (sub_pos.mpr (F.order p.1.property).1).ne')

end Frame
end SquarePeg.Encounter
