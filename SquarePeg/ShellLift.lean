import SquarePeg.AvoidingLift
import SquarePeg.AlignedIncidence
import SquarePeg.ShiftPin

/-!
# Moving the target across a first-hit rectangle

On the boundary of a strip compare the pushed difference at a fixed
target with the difference at the moving target αF. Small displacements
of the latter cancel by the independent right-side approximation of βE.
The proof does not require that E or F stay outside a smaller disk
in the interior of the strip.
-/

noncomputable section
namespace SquarePeg.ShellLift
open Set RelativePhase AlignedIncidence Exchange ShiftPin
open scoped unitInterval

def prediction (x y : ℂ) : ℂ := α * x + β * y

theorem target_identity (x y : ℂ) :
    prediction x y - α * y = Complex.I * (β * x - y) := by
  unfold prediction α β
  linear_combination x / 2 * Complex.I_sq

private theorem coeff_norm : ‖α‖ = Real.sqrt 2 / 2 ∧ ‖β‖ = Real.sqrt 2 / 2 := by
  have h (z : ℂ) (hz : Complex.normSq z = 1/2) : ‖z‖ = Real.sqrt 2 / 2 := by
    have hsq := Complex.sq_norm z
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [norm_nonneg z, Real.sqrt_nonneg 2, sq_nonneg (‖z‖ - Real.sqrt 2 / 2)]
  constructor <;> apply h <;>
    norm_num [α, β, Complex.normSq_apply, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]

/-- The same bound applies on a vertical or horizontal edge. -/
theorem edge_clearance (x y z : ℂ) {L R d : ℝ}
    (large : L ≤ ‖x‖ ∨ L ≤ ‖y‖) (short : ‖x-y‖ ≤ d) (hz : ‖z‖ ≤ R) :
    L - R - (Real.sqrt 2 / 2) * d ≤ ‖prediction x y - z‖ := by
  have ds : ‖x - prediction x y‖ = Real.sqrt 2 / 2 * ‖x-y‖ := by
    rw [show x - prediction x y = β * (x-y) by unfold prediction α β; ring,
      norm_mul, coeff_norm.2]
  have dt : ‖y - prediction x y‖ = Real.sqrt 2 / 2 * ‖x-y‖ := by
    rw [show y - prediction x y = α * (y-x) by unfold prediction α β; ring,
      norm_mul, coeff_norm.1, norm_sub_rev y x]
  have bd := mul_le_mul_of_nonneg_left short (show 0 ≤ Real.sqrt 2 / 2 by positivity)
  have lo := norm_sub_norm_le (prediction x y) z
  rcases large with h|h
  · linarith [norm_sub_norm_le x (prediction x y)]
  · linarith [norm_sub_norm_le y (prediction x y)]

private theorem bearing_formula {z : ℂ} (h : z ≠ 0) :
    (bearing z : ℂ) = z / (‖z‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).2
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

variable {X : Type*} [MetricSpace X] {K : Set X}

/-- A lift for the endpoint comparison on the rim, even when
βE = F somewhere in the interior. -/
theorem end_lift (C : I × X → X) (hC : Continuous C) (p : X)
    (h0 : ∀ x, C (0,x) = x) (h1 : ∀ x, C (1,x) = p)
    (E F : X → ℂ) (hE : Continuous E) (hF : Continuous F)
    (avoid : ∀ ε : ℝ, 0 < ε → ∃ g : X → ℂ, Continuous g ∧
      (∀ x, g x ≠ F x) ∧ ∀ x, ‖β * E x - g x‖ < ε)
    (hc : IsCompact K) (hne : K.Nonempty)
    (rim : ∀ x ∈ K, β * E x ≠ F x) :
    ¬ Essential (∅ : Set ↥K) (fun x => bearing (prediction (E x) (F x) - α * F x)) := by
  let f := fun x => prediction (E x) (F x) - α * F x
  have hf : Continuous f := by unfold f prediction; fun_prop
  have nf (x : X) (hx : x ∈ K) : f x ≠ 0 := by
    unfold f
    rw [target_identity]
    exact mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (rim x hx))
  have av : ∀ ε : ℝ, 0 < ε → ∃ g : X → ℂ, Continuous g ∧
      (∀ x, g x ≠ 0) ∧ ∀ x, ‖f x - g x‖ < ε := by
    intro ε he
    obtain ⟨g,hg,miss,near⟩ := avoid ε he
    refine ⟨fun x => Complex.I * (g x - F x), continuous_const.mul (hg.sub hF),
      fun x => mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (miss x)), ?_⟩
    intro x
    unfold f
    rw [target_identity, ← mul_sub, sub_sub_sub_cancel_right, norm_mul,
      Complex.norm_I, one_mul]
    exact near x
  obtain ⟨l,hl,el⟩ := approximation_lift C hC p h0 h1 f hf av hc hne nf
  intro ess
  apply ess
  refine ⟨l,hl,fun x => ?_,by simp⟩
  apply Subtype.ext
  exact (el x).trans (bearing_formula (nf x x.property)).symm

/-- Move a target on the rim. The parameter space X is the entire
closed rectangle and K is its boundary. The excluded side of the
signed test is negative. A perturbed equality can occur only there.
A strict margin permits arbitrarily small changes of the cuts. -/
theorem shell_lift (C : I × X → X) (hC : Continuous C) (p : X)
    (h0 : ∀ x, C (0,x) = x) (h1 : ∀ x, C (1,x) = p)
    (E F : X → ℂ) (hE : Continuous E) (hF : Continuous F)
    (avoid : ∀ ε : ℝ, 0 < ε → ∃ g : X → ℂ, Continuous g ∧
      (∀ x, g x ≠ F x) ∧ ∀ x, ‖β * E x - g x‖ < ε)
    (hc : IsCompact K) (hne : K.Nonempty)
    (rim : ∀ x ∈ K, β * E x ≠ F x)
    (ρ : ℂ → ℝ) (L R d : ℝ) (gap : R + Real.sqrt 2 / 2 * d < L)
    (edge : ∀ x ∈ K, ρ (prediction (E x) (F x)) < 0 →
      (L ≤ ‖E x‖ ∨ L ≤ ‖F x‖) ∧ ‖E x - F x‖ ≤ d)
    (Z : I × ↥K → ℂ) (bound : ∀ s, ‖Z s‖ ≤ R)
    (last : ∀ x : ↥K, Z (1,x) = α * F x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : I × ↥K → ℂ, Continuous P →
      (∀ s, ‖prediction (E s.2) (F s.2) - Z s - P s‖ < ε) →
      (∀ s, P s = 0 → ρ (prediction (E s.2) (F s.2)) < 0) →
      (∀ s, P s ≠ 0) ∧ ¬ Essential (∅ : Set ↥K) (fun x => bearing (P (0,x))) := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hc
  let B := fun x : ↥K => prediction (E x) (F x) - α * F x
  have hb : Continuous B := by unfold B prediction; fun_prop
  have nb (x : ↥K) : B x ≠ 0 := by
    unfold B
    rw [target_identity]
    exact mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (rim x x.property))
  obtain ⟨x,hx,minB⟩ := hc.exists_isMinOn hne
    (show Continuous (fun x => ‖prediction (E x) (F x) - α * F x‖) by
      unfold prediction; fun_prop).continuousOn
  let ε := min (L - R - Real.sqrt 2 / 2 * d) ‖B ⟨x,hx⟩‖
  refine ⟨ε, lt_min (by linarith) (norm_pos_iff.mpr (nb _)), ?_⟩
  intro P hP near side
  have clear (s : I × ↥K) : P s ≠ 0 := by
    intro eq
    obtain ⟨big,sh⟩ := edge s.2 s.2.property (side s eq)
    have lo := edge_clearance _ _ _ big sh (bound s)
    have hi := near s
    rw [eq, sub_zero] at hi
    exact (not_lt.mpr lo) (hi.trans_le (min_le_left _ _))
  refine ⟨clear, ?_⟩
  have tail (y : ↥K) : ‖B y - P (1,y)‖ < ‖B y‖ := by
    have h := near (1,y)
    rw [last] at h
    exact h.trans_le ((min_le_right _ _).trans
      (show ‖B ⟨x,hx⟩‖ ≤ ‖B y‖ from minB y.property))
  let Q := fun s : I × ↥K => B s.2 - (s.1.val : ℂ) * (B s.2 - P (1,s.2))
  have hQ : Continuous Q := by unfold Q; fun_prop
  have nq (s : I × ↥K) : Q s ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    apply not_le.mpr (tail s.2)
    calc
      _ = ‖(s.1.val : ℂ) * (B s.2 - P (1,s.2))‖ := congrArg norm eq
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.1.property.1]
        exact mul_le_of_le_one_left (norm_nonneg _) s.1.property.2
  intro bad
  have bad' : Essential ∅ (fun x => bearing (P (1,x))) :=
    essential_homotopy bad _ (continuous_bearing hP clear) 0 1
      (fun _ => rfl) (fun _ => rfl) (by simp)
  apply end_lift C hC p h0 h1 E F hE hF avoid hc hne rim
  exact essential_homotopy bad' _ (continuous_bearing hQ nq) 1 0
    (fun x => by simp [Q]) (fun x => by simp [Q,B]) (by simp)

end SquarePeg.ShellLift
