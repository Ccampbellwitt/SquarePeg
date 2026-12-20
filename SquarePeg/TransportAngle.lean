import SquarePeg.TransportContinuity
import SquarePeg.TransportScore

/-! Identify the real, unwrapped shift with the encounter turn. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval


open Encounter

variable (E : Reading) (s : Sectors E.γ)

theorem identify (b : 0 ≤ s.ρ P) (f : 0 ≤ s.ρ (P*E.R)) (r c : ℝ) :
    (s.ψ (E.γ r) P - s.ψ (E.γ r) (P*E.R)) -
    (s.ψ (E.γ c) P - s.ψ (E.γ c) (P*E.R)) = E.φ r - E.φ c := by
  let g := fun t => 2*π*(s.ψ (E.γ t) P - s.ψ (E.γ t) (P*E.R))
  have o : Continuous (fun t => s.ψ (E.γ t) P) :=
    s.cont.comp_continuous (E.cg.prodMk continuous_const)
      fun t => ⟨mem_range_self t,b,(E.off t).1⟩
  have w : Continuous (fun t => s.ψ (E.γ t) (P*E.R)) :=
    s.cont.comp_continuous (E.cg.prodMk continuous_const)
      fun t => ⟨mem_range_self t,f,(E.off t).2⟩
  have cg : Continuous g := continuous_const.mul (o.sub w)
  have e (t) : Circle.exp (g t) = Circle.exp (2*π*E.φ t) := by
    rw [from_spin (E.off t) (E.data.valid t).2.2]
    unfold g
    rw [mul_sub,Circle.exp_sub,s.lift _ (mem_range_self _) _ b (E.off t).1,
      s.lift _ (mem_range_self _) _ f (E.off t).2,div_div_div_cancel_right]
  have k := same_shift cg (continuous_const.mul E.data.cont) e r c
  unfold g at k
  apply mul_left_cancel₀ two_pi_pos.ne'
  linarith

theorem shift {W : I → ℂ} (b : 0 ≤ s.ρ P) (f : 0 ≤ s.ρ (P*E.R))
    (u : W 0 = P) (v : W 1 = P*E.R) :
    score s W E.r - score s W E.c =
      E.φ E.r - E.φ E.c + (around W E.R - around W Complex.I)/(2*π) := by
  simp only [score,u,v,E.data.atR,E.data.atC]
  have k := identify E s b f E.r E.c
  rw [E.data.atR,E.data.atC] at k
  rw [sub_div]
  linarith

end SquarePeg.Transport
