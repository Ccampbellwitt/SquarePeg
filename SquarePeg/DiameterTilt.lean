import SquarePeg.RootProjection

/-! A diameter-normalized projection coordinate X, and a length L on
the product of the two complementary diameter arcs. The last separation
hypothesis is the compactness bound away from the two common ends. -/

noncomputable section
namespace SquarePeg.Exchange.DiameterTilt
open Set
open scoped unitInterval

private theorem log_est {l c q : ℝ} (hc : 0 < c) (h : c ≤ l) (hu : l ≤ 1)
    (hq : |q| ≤ c / 4) : |q * Real.log l| ≤ (1-l)/4 := by
  have hl := lt_of_lt_of_le hc h
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr hl)
  rw [Real.log_inv] at e
  have hh : l * |Real.log l| ≤ 1-l := by
    rw [abs_of_nonpos (Real.log_nonpos hl.le hu)]
    apply le_trans (mul_le_mul_of_nonneg_left e hl.le)
    rw [mul_sub, mul_inv_cancel₀ hl.ne', mul_one]
  rw [abs_mul]
  have step := mul_le_mul_of_nonneg_right (hq.trans (div_le_div_of_nonneg_right h
    (show (0:ℝ) ≤ 4 by norm_num))) (abs_nonneg (Real.log l))
  linarith

private def slice (z : I × I) : I × I :=
  let a := 2 * (z.1 : ℝ) - 1
  let t := (z.2 : ℝ)
  let u := max a 0 + (1 - |a|)*t
  let v := max (-a) 0 + (1 - |a|)*t
  have ha : |a| ≤ 1 := abs_le.mpr (by
    dsimp [a]; constructor <;> linarith [z.1.property.1,z.1.property.2])
  have hl : 0 ≤ (1 - |a|)*t := mul_nonneg (sub_nonneg.mpr ha) z.2.property.1
  have hu : (1 - |a|)*t ≤ 1 - |a| := mul_le_of_le_one_right
    (sub_nonneg.mpr ha) z.2.property.2
  (⟨u,add_nonneg (le_max_right _ _) hl, by
    dsimp [u]; linarith [max_le (le_abs_self a) (abs_nonneg a)]⟩,
    ⟨v,add_nonneg (le_max_right _ _) hl, by
    dsimp [v]; linarith [max_le (neg_le_abs a) (abs_nonneg a)]⟩)

/-- Weak signs on the four edges give one zero continuum through the two mixed corners. -/
theorem rectangle (F : I × I → ℝ) (hf : Continuous F)
    (low : ∀ p : I × I, p.1 = 0 ∨ p.2 = 0 → F p ≤ 0)
    (high : ∀ p : I × I, p.1 = 1 ∨ p.2 = 1 → 0 ≤ F p) :
    ∃ K : Set (I × I), IsCompact K ∧ IsConnected K ∧
      (0,1) ∈ K ∧ (1,0) ∈ K ∧ ∀ p ∈ K, F p = 0 := by
  have hs : Continuous slice := by unfold slice; dsimp; fun_prop
  have lo (r : I) : (F ∘ slice) (r,0) ≤ 0 := by
    apply low
    rcases le_total (2*(r:ℝ)-1) 0 with h|h
    · left; apply Subtype.ext; simp [slice,max_eq_right h]
    · right; apply Subtype.ext; simp [slice,max_eq_right (neg_nonpos.mpr h)]; linarith
  have hi (r : I) : 0 ≤ (F ∘ slice) (r,1) := by
    apply high
    rcases le_total (2*(r:ℝ)-1) 0 with h|h
    · right; apply Subtype.ext
      simp [slice, max_eq_left (show 0 ≤ 1 - 2*(r:ℝ) by linarith),abs_of_nonpos h]
    · left; apply Subtype.ext
      simp [slice,max_eq_left h,abs_of_nonneg h]
  obtain ⟨S,hk,hc,hz,full⟩ := root_projection (F ∘ slice) (hf.comp hs) lo hi
  obtain ⟨a,ha⟩ := full 0
  obtain ⟨b,hb⟩ := full 1
  refine ⟨slice '' S,hk.image hs,hc.image _ hs.continuousOn,⟨_,ha,?_⟩,⟨_,hb,?_⟩,?_⟩
  · apply Prod.ext <;> apply Subtype.ext <;> norm_num [slice]
  · apply Prod.ext <;> apply Subtype.ext <;> norm_num [slice]
  · rintro _ ⟨p,hp,rfl⟩; exact hz p hp

/-- The clipped length is used only in the proof. Every point on the
connected set satisfies the exact logarithmic level and has length > c.
The parameter q is twice the inverse tilt, with either sign allowed. -/
theorem macro_level (X Y : I → ℝ) (L : I × I → ℝ)
    (hx : Continuous X) (hy : Continuous Y) (hl : Continuous L)
    (x0 : X 0 = 0) (x1 : X 1 = 1) (y0 : Y 0 = 0) (y1 : Y 1 = 1)
    (dist : ∀ p : I × I, |X p.1 - Y p.2| ≤ L p)
    (diam : ∀ p, L p ≤ 1) (c q : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (sep : ∀ p : I × I, L p ≤ c → 1/2 ≤ |X p.1 + Y p.2 - 1|)
    (hq : |q| ≤ c / 4) :
    ∃ K : Set (I × I), IsCompact K ∧ IsConnected K ∧
      (0,1) ∈ K ∧ (1,0) ∈ K ∧
      ∀ p ∈ K, c < L p ∧ X p.1 + Y p.2 - 1 + q * Real.log (L p) = 0 := by
  let F := fun p : I × I => X p.1 + Y p.2 - 1 + q * Real.log (max c (L p))
  have hf : Continuous F := by
    have he (p : I × I) : max c (L p) ≠ 0 := (hc.trans_le (le_max_left _ _)).ne'
    exact (((hx.comp continuous_fst).add (hy.comp continuous_snd)).sub continuous_const).add
      (continuous_const.mul ((continuous_const.max hl).log he))
  have est (p : I × I) := log_est hc (le_max_left c (L p))
    (max_le hc1 (diam p)) hq
  have low (p : I × I) (h : p.1 = 0 ∨ p.2 = 0) : F p ≤ 0 := by
    have h₁ := abs_le.mp (dist p)
    have h₂ := abs_le.mp (est p)
    have h₃ := le_max_right c (L p)
    unfold F
    rcases h with h|h
    · have hz : X p.1 = 0 := h ▸ x0
      linarith [diam p]
    · have hz : Y p.2 = 0 := h ▸ y0
      linarith [diam p]
  have high (p : I × I) (h : p.1 = 1 ∨ p.2 = 1) : 0 ≤ F p := by
    have h₁ := abs_le.mp (dist p)
    have h₂ := abs_le.mp (est p)
    have h₃ := le_max_right c (L p)
    unfold F
    rcases h with h|h
    · have hz : X p.1 = 1 := h ▸ x1
      linarith [diam p]
    · have hz : Y p.2 = 1 := h ▸ y1
      linarith [diam p]
  obtain ⟨K,hk,hs,a,b,hz⟩ := rectangle F hf low high
  refine ⟨K,hk,hs,a,b,?_⟩
  intro p hp
  have he := hz p hp
  unfold F at he
  have hh : c < L p := by
    apply lt_of_not_ge; intro h
    have h₀ := abs_le.mp (est p)
    rcases le_abs.mp (sep p h) with h'|h' <;> linarith [le_max_left c (L p)]
  rw [max_eq_right hh.le] at he
  exact ⟨hh,he⟩

end SquarePeg.Exchange.DiameterTilt
