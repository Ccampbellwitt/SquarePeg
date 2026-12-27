import SquarePeg.CutFlatness

/-!
# Angular separation at an interior endpoint of an empty lens

For a sufficiently small prediction on the cut, the two adjacent corners
subtend more than 90 degrees at the endpoint. The pivot makes an angle
greater than 45 degrees with each of them there. This excludes collapse
even when the curve is confined only to two cones of aperture 45 degrees.
No order, parameter, or rate of radial approach on the two arms is used.
-/

noncomputable section
namespace SquarePeg.CutAngles
open Set Filter Topology Exchange CutLens CutFlatness

variable {G : Set ℂ} {A B Z u : ℂ}

def scalar (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

def area (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

/-- The strict test automatically rules out zero vectors. -/
def Wide (x y : ℂ) : Prop := scalar x y < |area x y|

/-- Two cones, expressed by a two-coloring and the pairwise aperture
bound within each color. The colors need not agree with parameter arms. -/
def TwoCones (G : Set ℂ) (A : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ color : ℂ → Bool,
    ∀ X ∈ G, ‖X - A‖ < r → ∀ Y ∈ G, ‖Y - A‖ < r → color X = color Y →
      |area (X - A) (Y - A)| ≤ scalar (X - A) (Y - A)

/-- Each adjacent corner outside the ball at B gives this projection
bound. Writing D = B-A, the vector from B is (s-1)D+w. -/
private theorem projection {D w : ℂ} {s : ℝ}
    (hs : s ≤ 1/2) (hout : ‖D‖ ≤ ‖(s - 1) • D + w‖) :
    s * ‖D‖ ^ 2 + scalar D w ≤ ‖w‖ ^ 2 := by
  have hid : ‖(s - 1) • D + w‖ ^ 2 =
      (s - 1)^2 * ‖D‖ ^ 2 + 2 * (s - 1) * scalar D w + ‖w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, scalar, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have h := pow_le_pow_left₀ (norm_nonneg _) hout 2
  rw [hid] at h
  by_contra! hn
  have ht : 0 ≤ 1 - 2 * s := by linarith only [hs]
  linarith only [h, hn, sq_nonneg (s * ‖D‖),
    mul_nonneg ht ((sq_nonneg _).trans hn.le)]

/-- The two perpendicular projections have total square d² l². If the
adjacent rays failed the obtuse test both projections would be at most
l² in absolute value. -/
private theorem negative_sum {a b c l d : ℝ}
    (hc : 0 ≤ c) (hl : 0 < l) (hd : l < d / 2)
    (ha : c + a ≤ l ^ 2) (hb : c + b ≤ l ^ 2)
    (he : a ^ 2 + b ^ 2 = d ^ 2 * l ^ 2) : c + a + b < 0 := by
  by_contra! hn
  have hab : |a| ≤ l ^ 2 := abs_le.mpr (by constructor <;> linarith only [hn, ha, hb, hc])
  have hbb : |b| ≤ l ^ 2 := abs_le.mpr (by constructor <;> linarith only [hn, ha, hb, hc])
  have ha' := pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hbb 2
  rw [sq_abs] at ha' hb'
  have hpos : 0 < d ^ 2 - 2 * l ^ 2 := by
    have hh := mul_pos (show 0 < d - 2*l by linarith only [hd])
      (show 0 < d + 2*l by linarith only [hd,hl])
    linarith only [hh, sq_nonneg l]
  linarith only [he, ha', hb', mul_pos hpos (pow_pos hl 2)]

private theorem pivot_angles (x w : ℂ)
    (h : scalar (x + w) (x + Complex.I * w) < 0) :
    Wide (x + w) (x + (w + Complex.I * w)) ∧
    Wide (x + Complex.I * w) (x + (w + Complex.I * w)) := by
  have hx : scalar (x + w) (x + (w + Complex.I * w)) =
      scalar (x + w) (x + Complex.I * w) +
      area (x + w) (x + (w + Complex.I * w)) := by
    simp only [scalar, area, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hy : scalar (x + Complex.I * w) (x + (w + Complex.I * w)) =
      scalar (x + w) (x + Complex.I * w) -
      area (x + Complex.I * w) (x + (w + Complex.I * w)) := by
    simp only [scalar, area, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  constructor
  · unfold Wide
    rw [hx]
    exact lt_of_lt_of_le (add_lt_of_neg_left _ h) (le_abs_self _)
  · unfold Wide
    rw [hy, sub_eq_add_neg]
    exact lt_of_lt_of_le (add_lt_of_neg_left _ h) (neg_le_abs _)

/-- Finite scale test. Only the two neighbors need be in the clipping disk. -/
theorem separation (hlens : EmptyLens G A B) (hc : Corners G Z u)
    (hz : Z ∈ segment ℝ A B) (hne : Z ≠ A)
    (ht : ‖Z - A‖ ≤ ‖B - A‖ / 2) (hl : ‖u‖ < ‖B - A‖ / 2)
    (hin : ‖Z‖ + ‖u‖ ≤ 1) :
    scalar (Z + u - A) (Z + Complex.I * u - A) < 0 ∧
    Wide (Z + u - A) (Z + (u + Complex.I * u) - A) ∧
    Wide (Z + Complex.I * u - A) (Z + (u + Complex.I * u) - A) := by
  rw [segment_eq_image'] at hz
  obtain ⟨s, ⟨hs, _⟩, rfl⟩ := hz
  let D := B - A
  have hd : 0 < ‖D‖ := by unfold D; linarith only [hl, norm_nonneg u]
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at ht
  have hs' : s ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ hd
    unfold D
    linarith only [ht]
  have hp : 0 < s := lt_of_le_of_ne hs (by
    intro h0
    apply hne
    simp [← h0])
  have hout (w : ℂ) (hw : A + s • D + w ∈ G) (he : ‖w‖ = ‖u‖) :
      ‖D‖ ≤ ‖(s - 1) • D + w‖ := by
    have hi : ‖A + s • D + w‖ ≤ 1 :=
      (norm_add_le _ _).trans (by rw [he]; exact hin)
    have hsmall : ‖A + s • D + w - A‖ < ‖B - A‖ := by
      rw [show A + s • D + w - A = s • D + w by abel]
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      unfold D
      linarith only [ht,hl]
    have hv := hlens _ hw hi hsmall
    rw [show (s - 1) • D + w = A + s • D + w - B by
      rw [sub_smul, one_smul]; unfold D; abel]
    exact le_of_not_gt hv
  have hI : ‖Complex.I * u‖ = ‖u‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have ha := projection hs' (hout u hc.1 rfl)
  have hb := projection hs' (hout (Complex.I * u) hc.2.1 hI)
  rw [hI] at hb
  have hu : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hh : 0 < s * ‖D‖ ^ 2 := mul_pos hp (pow_pos hd 2)
    have hz : scalar D u = 0 := by simp [he, scalar]
    rw [hz, add_zero, he, norm_zero] at ha
    linarith only [ha, hh]
  have hid : scalar D u ^ 2 + scalar D (Complex.I * u) ^ 2 = ‖D‖ ^ 2 * ‖u‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, scalar, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hneg := negative_sum (mul_nonneg hs (sq_nonneg ‖D‖)) hu hl ha hb hid
  have hdot : scalar (s • D + u) (s • D + Complex.I * u) =
      s * (s * ‖D‖ ^ 2 + scalar D u + scalar D (Complex.I * u)) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, scalar, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hx := hdot.trans_lt (mul_neg_of_pos_of_neg hp hneg)
  rw [show A + s • (B - A) + u - A = s • D + u by unfold D; abel,
      show A + s • (B - A) + Complex.I * u - A = s • D + Complex.I * u by unfold D; abel,
      show A + s • (B - A) + (u + Complex.I * u) - A =
        s • D + (u + Complex.I * u) by unfold D; abel]
  exact ⟨hx, pivot_angles _ _ hx⟩

private theorem two_colors (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> simp

/-- The approach is an explicit hypothesis. Existence of one crossing
of the open chord does not imply an approach to either endpoint. -/
theorem square_of_two_cones (hG : IsCompact G) (hA : A ∈ G) (ha : ‖A‖ < 1)
    (hd : 0 < ‖B - A‖) (hlens : EmptyLens G A B) (happ : Approaches G A B)
    (hcones : TwoCones G A) : HasCenteredSquare G := by
  by_contra hno
  obtain ⟨r, hr, color, hcolor⟩ := hcones
  obtain ⟨z, v, hz, hv⟩ := happ
  obtain ⟨φ, hφ, hφv⟩ := collapsing_subsequence hG hA (fun j => (hv j).1) hz hno
  have hφz := hz.comp hφ.tendsto_atTop
  have hz0 : Tendsto (fun j => ‖z (φ j) - A‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hφz.sub_const A).norm
  have hl0 : Tendsto (fun j => ‖v (φ j)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hφv.norm
  have near (w : ℕ → ℂ) (hw : Tendsto w atTop (𝓝 0)) :
      ∀ᶠ j in atTop, ‖z (φ j) + w j - A‖ < r := by
    have h : Tendsto (fun j => ‖z (φ j) + w j - A‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((hφz.add hw).sub_const A).norm
    exact h.eventually (gt_mem_nhds hr)
  have ht := hz0.eventually (ge_mem_nhds (half_pos hd))
  have hl := hl0.eventually (gt_mem_nhds (half_pos hd))
  have hin : ∀ᶠ j in atTop, ‖z (φ j)‖ + ‖v (φ j)‖ ≤ 1 :=
    (hφz.norm.add hl0).eventually
      (ge_mem_nhds (by simpa using ha : ‖A‖ + 0 < 1))
  have hI : Tendsto (fun j => Complex.I * v (φ j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hφv.const_mul Complex.I
  have hvI : Tendsto (fun j => v (φ j) + Complex.I * v (φ j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hφv.add hI
  have bad : ∀ᶠ _j in (atTop : Filter ℕ), False := by
    filter_upwards [ht, hl, hin, near _ hφv, near _ hI, near _ hvI]
      with j htj hlj hij hX hY hV
    obtain ⟨hc, hm, hn⟩ := hv (φ j)
    obtain ⟨hxy, hxv, hyv⟩ := separation hlens hc hm hn htj hlj hij
    rcases two_colors (color (z (φ j) + v (φ j)))
        (color (z (φ j) + Complex.I * v (φ j)))
        (color (z (φ j) + (v (φ j) + Complex.I * v (φ j)))) with e | e | e
    · exact (not_le.mpr hxy) ((abs_nonneg _).trans (hcolor _ hc.1 hX _ hc.2.1 hY e))
    · exact (not_le.mpr hxv) (hcolor _ hc.1 hX _ hc.2.2 hV e)
    · exact (not_le.mpr hyv) (hcolor _ hc.2.1 hY _ hc.2.2 hV e)
  exact bad.exists.choose_spec

end SquarePeg.CutAngles
end
