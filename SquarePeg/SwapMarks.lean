import SquarePeg.HullFrame
import Mathlib.Tactic.LinearCombination

/-! Scale-free ratios for marked parents exchanging C and Z. -/
noncomputable section
namespace SquarePeg.Hull
open Complex

def markRatio (B C Z : ℂ) := (Z-B)/(Z-C)

variable {B C D P Z : ℂ}

private theorem mark_P (hb : B = P + I*(C-P)) (nz : Z ≠ C) :
    (1-I)*(Z-P) = (markRatio B C Z-I)*(Z-C) := by
  rw [sub_mul (markRatio _ _ _),markRatio,div_mul_cancel₀ _ (sub_ne_zero.mpr nz),hb]
  ring

private theorem mark_D (hb : B = P + I*(C-P)) (hd : D = C + I*(C-P)) (nz : Z ≠ C) :
    (1+I)*(Z-D) = (markRatio B C Z+I)*(Z-C) := by
  rw [add_mul (markRatio _ _ _),markRatio,div_mul_cancel₀ _ (sub_ne_zero.mpr nz),hb,hd]
  linear_combination (P-C) * Complex.I_sq

theorem mark_transform (hb : B = P + I*(C-P)) (hd : D = C + I*(C-P))
    (nz : Z ≠ C) (nd : Z ≠ D) :
    markRatio P D Z * (markRatio B C Z+I) = I*(markRatio B C Z-I) ∧
    markRatio B C Z+I ≠ 0 := by
  have e := mark_D hb hd nz
  constructor
  · apply mul_right_cancel₀ (sub_ne_zero.mpr nz)
    rw [mul_assoc,← e,mul_assoc,← mark_P hb nz,mul_left_comm (markRatio _ _ _),
      markRatio,div_mul_cancel₀ _ (sub_ne_zero.mpr nd)]
    linear_combination (Z-P)*Complex.I_sq
  · intro h
    rw [h,zero_mul] at e
    exact mul_ne_zero (show (1:ℂ)+I ≠ 0 by intro h; simpa using congrArg Complex.re h)
      (sub_ne_zero.mpr nd) e

theorem mark_components {r h : ℂ} (e : r * (h+I) = I*(h-I)) :
    ‖h+I‖^2 * r.re = 2*h.re ∧ ‖h+I‖^2 * r.im = ‖h‖^2 - 1 := by
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp [Complex.sq_norm,Complex.normSq_apply] at a b ⊢
  constructor
  · linear_combination h.re*a + (h.im+1)*b
  · linear_combination h.re*b - (h.im+1)*a

theorem open_mark (hb : B = P + I*(C-P)) (hd : D = C + I*(C-P))
    (nz : Z ≠ C) (nd : Z ≠ D) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hz : Z = P + (t:ℂ)*(D-P)) :
    ‖markRatio B C Z‖ = 1 ∧ (markRatio B C Z).re < 0 := by
  obtain ⟨e,ne⟩ := mark_transform hb hd nz nd
  obtain ⟨a,b⟩ := mark_components e
  have h : markRatio P D Z = ((t/(t-1):ℝ):ℂ) := by
    rw [markRatio,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
      div_eq_div_iff (sub_ne_zero.mpr nd) (sub_ne_zero.mpr
        (show (t:ℂ) ≠ 1 by exact_mod_cast ht.2.ne)),hz]
    ring
  rw [h,Complex.ofReal_re] at a
  rw [h,Complex.ofReal_im,mul_zero] at b
  have neg := mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr ne))
    (div_neg_of_pos_of_neg ht.1 (sub_neg.mpr ht.2))
  exact ⟨by nlinarith [norm_nonneg (markRatio B C Z)], by linarith⟩

variable {B' D' P' : ℂ}

/-- Swapping C and Z in two parents gives an exact signed residual. -/
theorem swap_difference (hb : B = P + I*(C-P))
    (hb' : B' = P' + I*(Z-P')) (hd' : D' = Z + I*(Z-P')) (nz : Z ≠ C) :
    (1-I)*(P-D') = (I*markRatio B' Z C-markRatio B C Z)*(Z-C) := by
  have d : (1-I)*(Z-D') = -I*(Z-B') := by rw [hd',hb']; ring
  have k : markRatio B' Z C*(Z-C) = B'-C := by
    rw [← neg_sub C Z,mul_neg,markRatio,div_mul_cancel₀ _ (sub_ne_zero.mpr nz.symm),neg_sub]
  rw [sub_mul (I*markRatio B' Z C),mul_assoc I, k]
  linear_combination d - mark_P hb nz

theorem swap_iff (hb : B = P + I*(C-P))
    (hb' : B' = P' + I*(Z-P')) (hd' : D' = Z + I*(Z-P')) (nz : Z ≠ C) :
    P = D' ↔ markRatio B' Z C = -I*markRatio B C Z := by
  have n : (1:ℂ)-I ≠ 0 := by intro h; simpa using congrArg Complex.re h
  rw [← sub_eq_zero,← mul_eq_zero_iff_left n,swap_difference hb hb' hd' nz,
    mul_eq_zero_iff_right (sub_ne_zero.mpr nz), sub_eq_zero]
  constructor
  · intro e
    rw [← e,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
  · intro e
    rw [e,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]

/-- Both signs are excluded even when the two parents use different charts. -/
theorem Frame.excludes_swap {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    {γ : ℝ → ℂ} {k k' : Chart γ} {b c d : T → ℝ} {p : T → ℂ}
    {b' c' d' : S → ℝ} {p' : S → ℂ}
    (f : Frame k b c d p) (g : Frame k' b' c' d' p')
    (t : T) (s : S) (nz : γ (c' s) ≠ γ (c t)) :
    let h := markRatio (γ (b t)) (γ (c t)) (γ (c' s))
    let h' := markRatio (γ (b' s)) (γ (c' s)) (γ (c t))
    h' ≠ -I*h ∧ h' ≠ I*h := by
  dsimp
  constructor
  · intro e
    exact f.off t (d' s) ((swap_iff (f.B t) (g.B s) (g.D s) nz).mpr e).symm
  · intro e
    apply g.off s (d t)
    symm
    apply (swap_iff (g.B s) (f.B t) (f.D t) nz.symm).mpr
    rw [e,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]

/-- Equal-radius ratios cannot be orthogonal once the two swaps are excluded. -/
theorem swap_nonorthogonal {h h' : ℂ} (avoid : h' ≠ -I*h ∧ h' ≠ I*h)
    (eq : ‖h‖ = ‖h'‖) : h.re*h'.re + h.im*h'.im ≠ 0 := by
  intro e
  have pos := mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr avoid.1))
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr avoid.2))
  have sq := congrArg (fun r : ℝ => r^2) eq
  change ‖h‖^2 = ‖h'‖^2 at sq
  have id : normSq (h'- -I*h) * normSq (h'-I*h) =
      (‖h‖^2 - ‖h'‖^2)^2 + 4 * (h.re*h'.re + h.im*h'.im)^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [id,sq,e] at pos
  norm_num at pos

end SquarePeg.Hull
