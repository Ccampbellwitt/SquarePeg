import SquarePeg.EncounterCharts

/-! Assemble the three endpoint tests, including both equality cases. -/
noncomputable section
namespace SquarePeg.Encounter.Frame
open Set Real AlignedIncidence
open scoped unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} {F : Frame Γ K}
    {H : Set (ℝ × ℝ)}

theorem c_start : Continuous (F.first (H := H)) :=
  F.cb.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

theorem c_end : Continuous (F.lastC (H := H)) :=
  F.cc.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

theorem c_mid : Continuous (F.middleR (H := H)) :=
  F.cmark.comp continuous_subtype_val

namespace Calibrated
variable (d : F.Calibrated H)

theorem same (x : F.upper H) (h : F.τ x = 0) :
    d.δ x (F.lastC x) = 3/8 := by
  have m := F.firstC x h
  have o := F.order x.val.1.property
  apply d.ps x _ (m.trans_lt o.1) o.2
  change Γ (F.lastC x) - Γ (F.d x.val.1) =
    Complex.I * (Γ (F.middleR x) - Γ (F.d x.val.1))
  rw [m]
  exact F.rot x.val.1

def readings (d : F.Calibrated H) : Readings (F.τ (H := H)) F.z F.w where
  cz := (F.cR.comp continuous_subtype_val).div_const _
  cw := continuous_const.div (continuous_const.mul (F.cR.comp continuous_subtype_val))
    (fun x => mul_ne_zero P_ne (F.R_ne x))
  pair := F.reciprocal
  miss x := ⟨d.offB x (F.middleR x),by rw [← F.w_end]; exact d.offD _ _⟩
  a x := d.α x (F.middleR x)
  b x := d.β x (F.middleR x)
  c x := d.δ x (F.lastC x)
  ca := by
    refine angle_cont (f := d.α) c_start c_mid (fun x => (F.middle_mem x).1)
      F.cfirst ?_ ?_ (fun x => (d.pa x).1) ?_
    · exact fun x s m => F.first_ne x s ⟨m.1,m.2.trans (F.middle_mem x).2⟩
    · exact fun x => (d.ca x).mono (Icc_subset_Icc le_rfl (F.middle_mem x).2)
    exact fun x s m => d.la x s ⟨m.1,m.2.trans (F.middle_mem x).2⟩
  cb := angle_cont (f := d.β) c_start c_mid (fun x => (F.middle_mem x).1)
    (F.cfirst.sub continuous_const) (fun x s _ => sub_ne_zero.mpr (d.offB x s))
    (fun x => (d.cb x).continuousOn) (fun x => (d.pb x).1) (fun x s _ => d.lb x s)
  cc := angle_cont (f := d.δ) c_mid c_end (fun x => (F.middle_mem x).2)
    (F.csecond.sub continuous_const) (fun x s _ => sub_ne_zero.mpr (d.offD x s))
    (fun x => (d.cd x).continuousOn) d.pd (fun x s _ => d.ld x s)
  la x := d.la x _ (F.middle_mem x)
  lb x := d.lb x _
  lc x := by rw [← F.w_end]; exact d.ld x _
  lo x h := by
    rw [F.firstC x h]
    exact ⟨(d.pa x).1,(d.pb x).1,d.same x h⟩
  hi x h := by
    have m := d.pd x
    rw [F.lastR x h] at m ⊢
    exact ⟨(d.pa x).2,(d.pb x).2,m⟩

end Calibrated
end SquarePeg.Encounter.Frame
