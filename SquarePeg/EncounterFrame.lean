import SquarePeg.EncounterOrder
import SquarePeg.ArcGauge

/-! Ordered real lifts, a moving middle mark and its DB projection. -/
noncomputable section
namespace SquarePeg.Encounter
open Set
open scoped unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ}

/-- K includes the collapsed parents. The formula on K is homogeneous
so it extends to every limit of genuine parents. -/
structure Frame (Γ : ℝ → ℂ) (K : Type*) [MetricSpace K] where
  cg : Continuous Γ
  period : Function.Periodic Γ 1
  inj : ∀ m M, M-m < 1 → InjOn Γ (Icc m M)
  b : K → ℝ
  c : K → ℝ
  d : K → ℝ
  cb : Continuous b
  cc : Continuous c
  cd : Continuous d
  bc : ∀ x, b x ≤ c x
  last : ∀ x, c x ≤ d x
  wrap : ∀ x, d x ≤ b x + 1
  rot : ∀ x, Γ (c x) - Γ (d x) = Complex.I * (Γ (b x) - Γ (d x))

def strip : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < p.1 + 1}

namespace Frame
variable (F : Frame Γ K)

def live : Set K := {x | F.b x < F.d x ∧ F.d x < F.b x + 1}

def r (p : K × I) : ℝ := F.b p.1 + (p.2 : ℝ) * (F.c p.1 - F.b p.1)

def proj (p : K × I) : ℝ × ℝ := (F.d p.1,F.r p+1)

theorem cr : Continuous F.r :=
  (F.cb.comp continuous_fst).add ((continuous_subtype_val.comp continuous_snd).mul
    ((F.cc.comp continuous_fst).sub (F.cb.comp continuous_fst)))

theorem cproj : Continuous F.proj :=
  (F.cd.comp continuous_fst).prodMk (F.cr.add continuous_const)

theorem start (x) : F.r (x,0) = F.b x := by simp [r]

theorem finish (x) : F.r (x,1) = F.c x := by simp [r]

theorem inside (p : K × I) : F.r p ∈ Icc (F.b p.1) (F.c p.1) := by
  have h := sub_nonneg.mpr (F.bc p.1)
  unfold r
  exact ⟨le_add_of_nonneg_right (mul_nonneg p.2.property.1 h),
    by linarith [mul_le_of_le_one_left h p.2.property.2]⟩

include F in
theorem distinct {a b : ℝ} (e : a < b) (h : b < a+1) : Γ a ≠ Γ b := by
  intro eq
  exact e.ne (F.inj a b (by linarith) (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le) eq)

theorem nonzero {x : K} (h : x ∈ F.live) : Γ (F.b x) - Γ (F.d x) ≠ 0 :=
  sub_ne_zero.mpr (F.distinct h.1 h.2)

theorem order {x : K} (h : x ∈ F.live) : F.b x < F.c x ∧ F.c x < F.d x := by
  have i := F.nonzero h
  have k := F.rot x
  constructor
  · refine (F.bc x).lt_of_ne fun e => ?_
    rw [← e] at k
    apply (show Complex.I ≠ 1 by intro e; simpa using congrArg Complex.im e)
    apply mul_right_cancel₀ i
    rw [one_mul,k.symm]
  · refine (F.last x).lt_of_ne fun e => ?_
    rw [e,sub_self] at k
    exact mul_ne_zero Complex.I_ne_zero i k.symm

theorem in_strip (p : ↥F.live × I) : F.proj (inc F.live p) ∈ strip := by
  have h := F.inside (inc F.live p)
  have l := p.1.property.2
  have u := (F.order p.1.property).2
  change F.d p.1 < F.r (inc F.live p) + 1 ∧ F.r (inc F.live p) + 1 < F.d p.1 + 1
  change F.b p.1 ≤ F.r (inc F.live p) ∧ F.r (inc F.live p) ≤ F.c p.1 at h
  constructor <;> linarith [h.1,h.2]

end Frame
end SquarePeg.Encounter
