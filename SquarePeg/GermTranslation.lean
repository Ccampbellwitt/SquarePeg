import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Direction selection for the local translation test. The origin is the marked
point. The orientation of a preceding arc points towards the origin. -/

open Filter Topology Complex

namespace SquarePeg.GermTranslation

noncomputable def det (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The two corner formulas, including both possible choices of forward arc. -/
theorem det_corner {z w e : ℂ} (he : e ≠ 0)
    (h : (z = 1 - I ∧ w = I) ∨ (z = -I ∧ w = 1 + I)) :
    0 < det e (w * e) ∧ 0 < det (z * e) (w * e) := by
  have hp := normSq_pos.mpr he
  rw [normSq_apply] at hp
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [det] <;> constructor <;> linarith

/-- A positive dilation of a clockwise quarter turn cannot keep all four
successive rays in a specified closed half-plane. -/
private theorem quarter_orbit {e v : ℂ} (he : e ≠ 0) (hv : v ≠ 0)
    (c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, 0 < det (((↑c : ℂ) * -I)^n * e) v := by
  by_contra! h
  have a := h 0
  have b := h 1
  have d := h 2
  have f := h 3
  simp [det, pow_succ] at a b d f
  have h₁ : e.re * v.im - e.im * v.re = 0 := by
    have t : 0 ≤ c^2 * (e.re * v.im - e.im * v.re) := by linarith
    exact le_antisymm (sub_nonpos.mpr a) (nonneg_of_mul_nonneg_right t (pow_pos hc 2))
  have h₂ : e.im * v.im + e.re * v.re = 0 := by
    have t : 0 ≤ c^3 * (e.im * v.im + e.re * v.re) := by linarith
    have s : c * (e.im * v.im + e.re * v.re) ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right s hc)
      (nonneg_of_mul_nonneg_right t (pow_pos hc 3))
  have hpos := mul_pos (normSq_pos.mpr he) (normSq_pos.mpr hv)
  rw [normSq_apply, normSq_apply] at hpos
  linarith [congrArg (fun x : ℝ => x^2) h₁, congrArg (fun x : ℝ => x^2) h₂]

theorem orbit_det {e v z : ℂ} (he : e ≠ 0) (hv : v ≠ 0)
    (hz : z = 1 - I ∨ z = -I) :
    ∃ n : ℕ, 0 < det (z^n * e) v := by
  rcases hz with rfl | rfl
  · obtain ⟨n, hn⟩ := quarter_orbit he hv 2 (by norm_num)
    have ht : (1 - I)^2 = ((↑(2 : ℝ) : ℂ) * -I) := by
      rw [sub_sq, I_sq]
      push_cast
      ring
    exact ⟨2*n, by rw [pow_mul, ht]; exact hn⟩
  · simpa using quarter_orbit he hv 1 (by norm_num)

noncomputable def unitDir (u : ℂ) : ℂ := ‖u‖⁻¹ • u

/-- Compactness gives an actual limiting direction without a tangent. -/
theorem direction_subseq {f : ℕ → ℂ} (hf : ∀ n, f n ≠ 0) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (unitDir ∘ f ∘ φ) atTop (𝓝 e) := by
  have h (n : ℕ) : (unitDir ∘ f) n ∈ Metric.sphere (0 : ℂ) 1 := by
    simp [Metric.mem_sphere, unitDir, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf n))]
  obtain ⟨e, he, φ, hφ, ht⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq h
  exact ⟨e, by simpa [Metric.mem_sphere] using he, φ, hφ, ht⟩

private theorem det_tendsto {f : ℕ → ℂ} {u : ℂ} (v : ℂ)
    (h : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun n => det (f n) v) atTop (𝓝 (det u v)) :=
  ((continuous_re.tendsto u |>.comp h).mul_const v.im).sub
    ((continuous_im.tendsto u |>.comp h).mul_const v.re)

private theorem det_unit {a b v : ℂ} (ha : a ≠ 0) :
    0 < det (b * unitDir a) v ↔ 0 < det (b * a) v := by
  have heq : det (b * unitDir a) v = ‖a‖⁻¹ * det (b * a) v := by
    simp [unitDir, det]
    ring
  rw [heq, mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr ha))]

/-- Actual inward-oriented rays with positive determinant occur arbitrarily
close to the marked point, assuming only a sequence in the germ and eventual
preservation of the germ under the corner similarity. -/
theorem inward_rays {G : Set ℂ} {z v : ℂ} {f : ℕ → ℂ}
    (hz : z = 1 - I ∨ z = -I)
    (hmap : ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ G → z * x ∈ G)
    (hf : ∀ n, f n ≠ 0) (hg : ∀ n, f n ∈ G)
    (ht : Tendsto f atTop (𝓝 0)) (hv : v ≠ 0) :
    ∃ᶠ x in 𝓝 (0 : ℂ), x ∈ G ∧ 0 < det (-x) v := by
  obtain ⟨e, he, φ, hφ, hd⟩ := direction_subseq hf
  have hen : e ≠ 0 := by intro h; simp [h] at he
  obtain ⟨k, hk⟩ := orbit_det hen (neg_ne_zero.mpr hv) hz
  have hlim (m : ℕ) : Tendsto (fun n => z^m * f (φ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ht.comp hφ.tendsto_atTop).const_mul (z^m)
  have hmem (m : ℕ) : ∀ᶠ n in atTop, z^m * f (φ n) ∈ G := by
    induction m with
    | zero => exact Eventually.of_forall fun n => by simpa using hg (φ n)
    | succ m ih =>
      filter_upwards [ih, (hlim m).eventually hmap] with n hn hm
      rw [pow_succ', mul_assoc]
      exact hm hn
  have hp := (det_tendsto (-v) (hd.const_mul (z^k))).eventually (lt_mem_nhds hk)
  intro h
  obtain ⟨n, hn, hm, hq⟩ := ((hlim k).eventually h |>.and ((hmem k).and hp)).exists
  have hs := (det_unit (b := z^k) (v := -v) (hf (φ n))).mp hq
  apply hn
  refine ⟨hm, ?_⟩
  simp [det] at hs ⊢
  linarith

/-- The germ is parametrized outwards from zero. Two actual points in
parameter order give an inward-oriented secant for the preceding arc. -/
theorem preceding_secant {γ : ℝ → ℂ} {r : ℝ} {z v : ℂ} {t : ℕ → ℝ}
    (hz : z = 1 - I ∨ z = -I)
    (hmap : ∀ᶠ x in 𝓝 (0 : ℂ),
      x ∈ γ '' Set.Ioo 0 r → z * x ∈ γ '' Set.Ioo 0 r)
    (htr : ∀ n, t n ∈ Set.Ioo 0 r) (ht : Tendsto t atTop (𝓝 0))
    (hf : ∀ n, γ (t n) ≠ 0) (hγ : Tendsto (γ ∘ t) atTop (𝓝 0))
    (hv : v ≠ 0) :
    ∃ a b : ℝ, 0 < b ∧ b < a ∧ a < r ∧ 0 < det (γ b - γ a) v := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hp⟩ := (inward_rays (f := γ ∘ t) hz hmap hf
    (fun n => ⟨t n, htr n, rfl⟩) hγ hv).exists
  have hd : Tendsto (fun n => γ (t n) - γ a) atTop (𝓝 (-γ a)) := by
    simpa [Function.comp_def] using hγ.sub_const (γ a)
  obtain ⟨n, hn, hd'⟩ := ((ht.eventually (gt_mem_nhds ha.1)).and
    ((det_tendsto v hd).eventually (lt_mem_nhds hp))).exists
  exact ⟨a, t n, (htr n).1, hn, ha.2, hd'⟩

/-- For a forward germ containing the images under multiplier b of a
sequence tending to the marked point, positivity on its limiting direction
produces an outward-oriented secant. Use b = 1 or b = z with det_corner. -/
theorem forward_secant {γ : ℝ → ℂ} {r : ℝ} {b e v : ℂ} {f : ℕ → ℂ}
    {t : ℕ → ℝ} (htr : ∀ n, t n ∈ Set.Ioo 0 r)
    (ht : Tendsto t atTop (𝓝 0)) (hf : ∀ n, f n ≠ 0)
    (hγ : ∀ n, γ (t n) = b * f n) (hl : Tendsto f atTop (𝓝 0))
    (hd : Tendsto (unitDir ∘ f) atTop (𝓝 e)) (hp : 0 < det (b * e) v) :
    ∃ a c : ℝ, 0 < a ∧ a < c ∧ c < r ∧ 0 < det (γ c - γ a) v := by
  obtain ⟨n, hn⟩ := ((det_tendsto v (hd.const_mul b)).eventually (lt_mem_nhds hp)).exists
  have hpos := (det_unit (b := b) (v := v) (hf n)).mp hn
  have hs : Tendsto (fun m => b * f n - b * f m) atTop (𝓝 (b * f n)) := by
    simpa using (hl.const_mul b).const_sub (b * f n)
  obtain ⟨m, hm, hm'⟩ := ((ht.eventually (gt_mem_nhds (htr n).1)).and
    ((det_tendsto v hs).eventually (lt_mem_nhds hpos))).exists
  exact ⟨t m, t n, (htr m).1, hm, (htr n).2, by rw [hγ, hγ]; exact hm'⟩

/-- A fixed secant passing the limiting direction test also passes the test
for every sufficiently late actual translation vector. -/
theorem eventual_translation_det {f : ℕ → ℂ} {e w u : ℂ}
    (hf : ∀ n, f n ≠ 0) (hd : Tendsto (unitDir ∘ f) atTop (𝓝 e))
    (hp : 0 < det u (w * e)) :
    ∀ᶠ n in atTop, 0 < det u (w * f n) := by
  have flip (x : ℂ) : det x (-u) = det u x := by simp [det]; ring
  rw [← flip] at hp
  filter_upwards [(det_tendsto (-u) (hd.const_mul w)).eventually (lt_mem_nhds hp)] with n hn
  rw [← flip]
  exact (det_unit (b := w) (v := -u) (hf n)).mp hn

end SquarePeg.GermTranslation
