import SquarePeg.EncounterPair
import SquarePeg.EncounterUpper

/-! The two reciprocal coordinates on the actual ordered pair space. -/
noncomputable section
namespace SquarePeg.Encounter
open Real Set
open scoped ComplexConjugate unitInterval

theorem P_ne : P ≠ 0 := by
  intro h
  simpa [P] using congrArg Complex.re h

theorem P_sq : P * P = 2*Complex.I := by
  unfold P
  linear_combination Complex.I_mul_I

theorem P_norm : ‖P‖ = √2 := by
  have h : ‖P‖^2 = 2 := by norm_num [Complex.sq_norm,Complex.normSq_apply,P]
  rw [← h, Real.sqrt_sq (norm_nonneg P)]

namespace Frame
variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} (F : Frame Γ K)
    {H : Set (ℝ × ℝ)}

def shape (p : ↥F.live × I) (s : ℝ) :=
  (Γ s - Γ (F.d p.1)) / (Γ (F.b p.1) - Γ (F.d p.1))

def R (p : ↥F.live × I) := F.shape p (F.mark p)

theorem B (p : ↥F.live × I) : F.shape p (F.b p.1) = 1 := div_self (F.nonzero p.1.property)

theorem C (p : ↥F.live × I) : F.shape p (F.c p.1) = Complex.I := by
  rw [shape,F.rot,mul_div_cancel_right₀ _ (F.nonzero p.1.property)]

theorem D (p : ↥F.live × I) : F.shape p (F.d p.1) = 0 := by simp [shape]

theorem S {p : ↥F.live × I} {s : ℝ} (h : F.Rotated p s) :
    F.shape p s = Complex.I * F.R p := by
  unfold R shape Rotated at *
  rw [h,mul_div_assoc]

theorem shape_inj (p : ↥F.live × I) :
    InjOn (F.shape p) (Icc (F.b p.1) (F.d p.1)) := by
  intro u hu v hv e
  have h := p.1.property.2
  apply F.inj _ _ (by linarith : F.d p.1 - F.b p.1 < 1) hu hv
  exact sub_left_inj.mp ((div_left_inj' (F.nonzero p.1.property)).mp e)

theorem shape_distinct {p : ↥F.live × I} (lo : 0 < p.2) (hi : p.2 < 1) :
    F.R p ≠ 1 ∧ F.R p ≠ Complex.I := by
  have k := F.shape_inj p
  have m := F.strict p lo hi
  have pc : F.c p.1 ∈ Icc (F.b p.1) (F.d p.1) := ⟨F.bc _,F.last _⟩
  have pr : F.mark p ∈ Icc (F.b p.1) (F.d p.1) :=
    ⟨m.1.le,(F.turn_bound p).1.le⟩
  exact ⟨fun h => m.1.ne (k (left_mem_Icc.mpr p.1.property.1.le) pr ((F.B p).trans h.symm)),
    fun h => m.2.ne (k pr pc (h.trans (F.C p).symm))⟩

theorem R_ne (p : ↥F.live × I) : F.R p ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (F.distinct (F.turn_bound p).1 (F.turn_bound p).2))
    (F.nonzero p.1.property)

theorem cR : Continuous F.R := by
  have x := continuous_subtype_val (p := fun x => x ∈ F.live)
  have d : Continuous (fun p : ↥F.live × I => Γ (F.d p.1)) :=
    F.cg.comp (F.cd.comp (x.comp continuous_fst))
  exact ((F.cg.comp F.cmark).sub d).div ((F.cg.comp (F.cb.comp
    (x.comp continuous_fst))).sub d) (fun p => F.nonzero p.1.property)

def z (p : F.upper H) := F.R p / P

def w (p : F.upper H) := Complex.I / (P*F.R p)

theorem reciprocal (p : F.upper H) : F.z p * F.w p = 1/2 := by
  rw [z,w,div_mul_div_comm,← mul_assoc,P_sq]
  have n := F.R_ne p
  have i := Complex.I_ne_zero
  field_simp
  ring

theorem ratio (p : F.upper H) : ‖F.R p‖ = √2 * ‖F.z p‖ := by
  rw [z,norm_div,P_norm,mul_div_cancel₀ _ (by positivity : √2 ≠ 0)]

end Frame
end SquarePeg.Encounter
