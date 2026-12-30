import SquarePeg.AlignedIncidence
import SquarePeg.BandLift

/-! Relative phase of the two successive sides of one genuine triangle.
This lift uses the two missing-corner residuals, not the chord direction.
All angles in this file are in radians. -/

noncomputable section
namespace SquarePeg.SideIndex
open Set AlignedIncidence Exchange
open scoped Real unitInterval

abbrev Strip := ℝ × ↥(Ioo (0 : ℝ) 1)

def shift (u : Strip) : Strip := (u.1 + 1, u.2)

def probe (ρ : ℂ → ℝ) (A B : ℂ) : ℂ :=
  ρ (A + Complex.I * (B - A)) + ρ (B + Complex.I * (B - A)) * Complex.I

def side (γ : ℝ → ℂ) (ρ : ℂ → ℝ) (u : Strip) : ℂ :=
  probe ρ (γ u.1) (γ (u.1 + u.2.val))

private theorem periods {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (he : ∀ x, Circle.exp (f x) = 1) :
    ∃ n : X → ℤ, Continuous n ∧ ∀ x, f x = n x * (2 * π) := by
  choose n hn using fun x => Circle.exp_eq_one.mp (he x)
  refine ⟨n, Int.isClosedEmbedding_coe_real.toIsEmbedding.continuous_iff.mpr ?_, hn⟩
  have h : (Int.cast ∘ n : X → ℝ) = fun x => f x / (2 * π) := by
    funext x
    rw [hn, mul_div_cancel_right₀ _ (by positivity : (2:ℝ) * π ≠ 0)]
    rfl
  rw [h]
  exact hf.div_const _

private def origin : Strip := (0, ⟨1/2, by constructor <;> norm_num⟩)

private def contract (p : I × Strip) : Strip :=
  ((1 - p.1.val) * p.2.1,
    ⟨(1 - p.1.val) * p.2.2.val + p.1.val * (1/2), by
      exact (convex_Ioo (𝕜 := ℝ) (0:ℝ) 1) p.2.2.property
        (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩)

/-- A single angle on the full strip and a common integer deck increment. -/
theorem strip_lift (γ : ℝ → ℂ) (ρ : ℂ → ℝ)
    (hc : Continuous γ) (hr : Continuous ρ)
    (hp : ∀ s, γ (s+1) = γ s) (hn : ∀ u, side γ ρ u ≠ 0) :
    ∃ (θ : Strip → ℝ) (m : ℤ), Continuous θ ∧
      (∀ u, Circle.exp (θ u) = bearing (side γ ρ u)) ∧
      ∀ u, θ (shift u) = θ u + m * (2 * π) := by
  have hs : Continuous (side γ ρ) := by unfold side probe; fun_prop
  have ht : Continuous contract := by
    unfold contract
    exact Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)
  have h0 (u : Strip) : contract (0,u) = u := by simp [contract]
  have h1 (u : Strip) : contract (1,u) = origin := by simp [contract, origin]
  obtain ⟨θ,hθ,he⟩ := contraction_lift contract ht origin h0 h1 _ (continuous_bearing hs hn)
  have hshift : Continuous shift := by unfold shift; fun_prop
  have hd (u : Strip) : Circle.exp (θ (shift u) - θ u) = 1 := by
    rw [Circle.exp_sub, he, he]
    have per : side γ ρ (shift u) = side γ ρ u := by
      unfold side shift
      dsimp only
      rw [hp, add_right_comm u.1 1, hp]
    rw [per, div_self']
  obtain ⟨n,hc',hd'⟩ := periods _ ((hθ.comp hshift).sub hθ) hd
  letI : PreconnectedSpace ↥(Ioo (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  refine ⟨θ,n origin,hθ,he,?_⟩
  intro u
  have e := isPreconnected_univ.constant hc'.continuousOn (mem_univ u) (mem_univ origin)
  have hh := hd' u
  rw [e] at hh
  exact (sub_eq_iff_eq_add'.mp hh)

private theorem bearing_quarter {z : ℂ} (hz : z ≠ 0) :
    bearing (Complex.I * z) = bearing z * Circle.exp (π/2) := by
  have eq (a : ℂ) : (‖a‖ : ℂ) * (bearing a : ℂ) = a :=
    Complex.norm_mul_exp_arg_mul_I _
  have h := eq (Complex.I * z)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  apply Circle.ext
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [h, Circle.coe_mul, ← mul_assoc, eq, Circle.coe_exp, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, mul_comm]

/-- On A,B,Q the second side rotates the actual residual by precisely i.
Both components use the identical fourth point. -/
theorem triangle (ρ : ℂ → ℝ) (A B Q : ℂ)
    (h : Q = B + Complex.I * (B - A)) (ha : ρ A = 0) (hq : ρ Q = 0) :
    probe ρ B Q = Complex.I * probe ρ A B := by
  have ea : B + Complex.I * (Q - B) = A := by
    rw [h, add_sub_cancel_left, ← mul_assoc, Complex.I_mul_I]
    ring
  have ep : Q + Complex.I * (Q - B) = A + Complex.I * (B - A) := by
    rw [h, add_sub_cancel_left, ← mul_assoc, Complex.I_mul_I]
    ring
  unfold probe
  rw [ea, ha, ep, ← h, hq]
  simp [mul_comm]

/-- Continuous integer label on any family of successive legs, including
families with no connectedness or regularity assumptions. -/
theorem relative {X : Type*} [TopologicalSpace X] (z : Strip → ℂ)
    (θ : Strip → ℝ) (hθ : Continuous θ) (he : ∀ u, Circle.exp (θ u) = bearing (z u))
    (p q : X → Strip) (hp : Continuous p) (hq : Continuous q)
    (hn : ∀ x, z (p x) ≠ 0) (hr : ∀ x, z (q x) = Complex.I * z (p x)) :
    ∃ n : X → ℤ, Continuous n ∧ ∀ x, θ (q x) - θ (p x) - π/2 = n x * (2 * π) := by
  apply periods _ (((hθ.comp hq).sub (hθ.comp hp)).sub continuous_const)
  intro x
  dsimp only [Function.comp_apply]
  rw [sub_sub, Circle.exp_sub, Circle.exp_add, he, he, hr, bearing_quarter (hn x), div_self']

end SquarePeg.SideIndex
