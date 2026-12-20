import SquarePeg.EncounterLift

/-!
# Reading one marked pair

The first and second angular charts are on the very same traversal.
The two normalized copies have missing points at coordinate one.
-/
noncomputable section
namespace SquarePeg.Encounter.Frame
open Set Real AlignedIncidence
open scoped unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} (F : Frame Γ K)
    {H : Set (ℝ × ℝ)}

def first (x : F.upper H) := F.b x.val.1
def lastC (x : F.upper H) := F.c x.val.1
def middleR (x : F.upper H) := F.mark x
def τ (x : F.upper H) := x.val.2
def firstView (q : ↥(F.upper H) × ℝ) := F.shape q.1 q.2 / P
def secondView (q : ↥(F.upper H) × ℝ) := F.shape q.1 q.2 / (P*F.R q.1)

theorem cshape :
    Continuous (fun q : ↥(F.upper H) × ℝ => F.shape q.1 q.2) := by
  have y : Continuous (fun q : ↥(F.upper H) × ℝ => q.1.val.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
  have d := F.cg.comp (F.cd.comp y)
  exact ((F.cg.comp continuous_snd).sub d).div (((F.cg.comp (F.cb.comp y))).sub d)
    (fun q => F.nonzero q.1.val.1.property)

theorem cfirst : Continuous (F.firstView (H := H)) := F.cshape.div_const _

theorem csecond : Continuous (F.secondView (H := H)) := F.cshape.div
  (continuous_const.mul (F.cR.comp (continuous_subtype_val.comp continuous_fst)))
  (fun q => mul_ne_zero P_ne (F.R_ne q.1))

theorem first_ne (x : F.upper H) (s : ℝ) (h : s ∈ Icc (F.first x) (F.lastC x)) :
    F.firstView (x,s) ≠ 0 := by
  have k : s < F.d x.val.1 := h.2.trans_lt (F.order x.val.1.property).2
  have m : F.d x.val.1 < s + 1 := x.val.1.property.2.trans_le (add_le_add_right h.1 1)
  exact div_ne_zero (div_ne_zero (sub_ne_zero.mpr (F.distinct k m))
    (F.nonzero x.val.1.property)) P_ne

structure Calibrated (H : Set (ℝ × ℝ)) where
  α : ↥(F.upper H) → ℝ → ℝ
  β : ↥(F.upper H) → ℝ → ℝ
  δ : ↥(F.upper H) → ℝ → ℝ
  ca : ∀ x, ContinuousOn (α x) (Icc (F.first x) (F.lastC x))
  cb : ∀ x, Continuous (β x)
  cd : ∀ x, Continuous (δ x)
  offB : ∀ (x : F.upper H) s, F.firstView (x,s) ≠ 1
  offD : ∀ (x : F.upper H) s, F.secondView (x,s) ≠ 1
  la : ∀ x s, s ∈ Icc (F.first x) (F.lastC x) →
    Circle.exp (2*π*α x s) = bearing (F.firstView (x,s))
  lb : ∀ x s, Circle.exp (2*π*β x s) = bearing (F.firstView (x,s) - 1)
  ld : ∀ x s, Circle.exp (2*π*δ x s) = bearing (F.secondView (x,s) - 1)
  pa : ∀ x, α x (F.first x) = -1/8 ∧ α x (F.lastC x) = 1/8
  pb : ∀ x, β x (F.first x) = -3/8 ∧ β x (F.lastC x) = 3/8
  pd : ∀ x, δ x (F.middleR x) = -3/8
  ps : ∀ x s, F.middleR x < s → s < F.d x.val.1 → F.Rotated x s → δ x s = 3/8
  periodB : ∀ x s, β x (s+1) = β x s + 1
  periodD : ∀ x s, δ x (s+1) = δ x s + 1

theorem middle_mem (x : F.upper H) :
    F.middleR x ∈ Icc (F.first x) (F.lastC x) := F.middle x

theorem w_end (x : F.upper H) : F.secondView (x,F.lastC x) = F.w x := by
  simp only [secondView,lastC,w,C]

theorem firstC (x : F.upper H) (h : F.τ x = 0) :
    F.middleR x = F.first x := by
  change x.val.2 = 0 at h
  change F.r (x.val.1.val,x.val.2) = F.b x.val.1
  rw [h,F.start]

theorem lastR (x : F.upper H) (h : F.τ x = 1) :
    F.middleR x = F.lastC x := by
  change x.val.2 = 1 at h
  change F.r (x.val.1.val,x.val.2) = F.c x.val.1
  rw [h,F.finish]

end SquarePeg.Encounter.Frame
