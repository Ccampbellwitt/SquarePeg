import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Excluding an interval of rotated contacts

The disk construction is used only through its one-sided chord samples
on every nontrivial subarc. The second arm is represented by its image T.
No continuous choice of the parameter of a rotated contact is needed.
-/

noncomputable section
namespace SquarePeg.ShiftPin

open Set Complex Filter Topology

def α : ℂ := (1 + I) / 2
def β : ℂ := (1 - I) / 2

theorem pin_norm (z : ℂ) : 2 * ‖z - β * z‖ ^ 2 = ‖z‖ ^ 2 := by
  have h : z - β * z = α * z := by unfold α β; ring
  rw [h, Complex.sq_norm, Complex.normSq_mul, Complex.sq_norm]
  have ha : Complex.normSq α = 1/2 := by
    norm_num [α, Complex.normSq_apply, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  rw [ha]
  ring

theorem pin_shift (z w : ℂ) :
    α * z + β * (β * w) = z / 2 - I * (w / 2 - z / 2) := by
  unfold α β
  linear_combination (w / 4) * Complex.I_sq

theorem pin_center (z : ℂ) : α * (β * z) = z / 2 := by
  unfold α β
  linear_combination (-z / 4) * Complex.I_sq

/-- Either direction of a common shift of a pair of endpoints
into the open right domain is enough. -/
def RightSamples (ρ : ℂ → ℝ) : Prop :=
  ∀ (f : ℝ → ℂ) (a b : ℝ), a < b → ContinuousOn f (Icc a b) →
    InjOn f (Icc a b) → (∀ t ∈ Icc a b, ρ (f t) = 0) →
    ∃ s ∈ Icc a b, ∃ t ∈ Icc a b,
      (ρ (f s - I * (f t - f s)) < 0 ∧ ρ (f t - I * (f t - f s)) < 0) ∨
      (ρ (f s + I * (f t - f s)) < 0 ∧ ρ (f t + I * (f t - f s)) < 0)

/-- The long-chord condition near just one parameter forces a break in
the pin in any open neighborhood where the signed side bounds apply. -/
theorem no_open_pin {E : ℝ → ℂ} {U : Set ℝ} {T : Set ℂ} {p d : ℝ}
    {ρ : ℂ → ℝ} (samples : RightSamples ρ)
    (hU : IsOpen U) (hp : p ∈ U) (hc : ContinuousOn E U) (hi : InjOn E U)
    (hscale : 2 * d ^ 2 < ‖E p‖ ^ 2)
    (haxis : ∀ y ∈ T, ρ (α * y) ≤ 0)
    (hlong : ∀ u ∈ U, ∀ y ∈ T, d ≤ ‖E u - y‖ → 0 ≤ ρ (α * E u + β * y)) :
    ∃ u ∈ U, β * E u ∉ T := by
  by_contra! pin
  have hdist : d < ‖E p - β * E p‖ := by
    nlinarith [pin_norm (E p), norm_nonneg (E p - β * E p)]
  have cp : ContinuousAt E p := hc.continuousAt (hU.mem_nhds hp)
  have hf : ContinuousAt (fun z : ℝ × ℝ => ‖E z.1 - β * E z.2‖) (p,p) :=
    ((cp.comp (continuous_fst.continuousAt)).sub
      (continuousAt_const.mul (cp.comp continuous_snd.continuousAt))).norm
  have nb : {z : ℝ × ℝ | d < ‖E z.1 - β * E z.2‖} ∈ 𝓝 (p,p) :=
    hf.eventually (lt_mem_nhds hdist)
  obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp nb
  obtain ⟨a,b,hp',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (hU.mem_nhds hp) (inter_mem hA hB))
  let S := Icc p ((p+b)/2)
  have hs : S ⊆ U ∩ (A ∩ B) := by
    intro t ht
    exact hab ⟨hp'.1.trans_le ht.1, ht.2.trans_lt (by linarith [hp'.2])⟩
  let f : ℝ → ℂ := fun x => E x / 2
  have both (s : ℝ) (hs' : s ∈ S) (t : ℝ) (ht : t ∈ S) :
      0 ≤ ρ (f s - I * (f t - f s)) := by
    unfold f
    rw [← pin_shift]
    have ds : d < ‖E s - β * E t‖ := @sub (s,t) (show (s,t) ∈ A ×ˢ B from
      ⟨(hs hs').2.1,(hs ht).2.2⟩)
    exact hlong s (hs hs').1 _ (pin t (hs ht).1) ds.le
  have hz (t : ℝ) (ht : t ∈ S) : ρ (f t) = 0 := by
    have le := haxis _ (pin t (hs ht).1)
    rw [pin_center] at le
    exact le_antisymm le (by simpa [f] using both t ht t ht)
  have hfc : ContinuousOn f S := (hc.mono (hs.trans inter_subset_left)).div_const _
  have hfi : InjOn f S := by
    intro x hx y hy eq
    exact hi (hs hx).1 (hs hy).1 ((div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp eq)
  obtain ⟨s,hs',t,ht,h | h⟩ :=
    samples f p ((p+b)/2) (by linarith [hp'.2]) hfc hfi hz
  · exact not_le_of_gt h.1 (both s hs' t ht)
  · rw [show f t + I * (f t - f s) = f t - I * (f s - f t) by ring] at h
    exact not_le_of_gt h.2 (both t ht s hs')

end SquarePeg.ShiftPin
