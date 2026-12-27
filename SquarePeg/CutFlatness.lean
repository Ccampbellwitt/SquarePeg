import SquarePeg.CutLens
import SquarePeg.ProtectedMidpoint

/-!
# When a sequence of predictions on an empty lens forces a square

The endpoint A and the chord AB are fixed throughout. The condition on
strips allows their directions and offsets to vary independently at every
scale. The approach hypothesis is separate from existence of a single
prediction on the open chord.
-/

noncomputable section
namespace SquarePeg.CutFlatness
open Set Filter Topology Real Exchange CutLens

variable {G : Set ℂ} {A B Z u : ℂ} {ε : ℝ}

/-- The three genuine corners, viewed from the missing one. -/
def Corners (G : Set ℂ) (Z u : ℂ) : Prop :=
  Z + u ∈ G ∧ Z + Complex.I * u ∈ G ∧ Z + (u + Complex.I * u) ∈ G

/-- A strip of half-width εr covers the set in the closed radius-r ball. -/
def Strip (G : Set ℂ) (A : ℂ) (r ε : ℝ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ b : ℝ, ∀ X ∈ G, ‖X - A‖ ≤ r →
    |(w * (X - A)).re - b| ≤ ε * r

def ThinAt (G : Set ℂ) (A : ℂ) (ε : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Strip G A r ε

/-- Unoriented tangent, formulated as a fixed line through A. -/
def HasTangent (G : Set ℂ) (A : ℂ) : Prop :=
  ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ X ∈ G, ‖X - A‖ < r → |(w * (X - A)).re| ≤ ε * ‖X - A‖

theorem HasTangent.thinAt (h : HasTangent G A) (he : 0 < ε) : ThinAt G A ε := by
  obtain ⟨w, hw, H⟩ := h
  obtain ⟨r, hr, H⟩ := H ε he
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with s hs
  refine ⟨w, hw, 0, fun X hX hx => ?_⟩
  rw [sub_zero]
  exact (H X hX (lt_of_le_of_lt hx hs)).trans (mul_le_mul_of_nonneg_left hx he.le)

theorem diagonal (u : ℂ) : ‖u + Complex.I * u‖ = √2 * ‖u‖ := by
  rw [show u + Complex.I * u = (1 + Complex.I) * u by ring, norm_mul]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg (1 + Complex.I)), Complex.sq_norm, Complex.normSq_apply]
  norm_num

/-- Simultaneous small projections of the three corners bound the leg. -/
theorem strip_inequality (hc : Corners G Z u) (he : 0 ≤ ε)
    (hs : Strip G A (‖Z - A‖ + √2 * ‖u‖) ε) :
    (1 - 4 * ε) * ‖u‖ ≤ 2 * √2 * ε * ‖Z - A‖ := by
  obtain ⟨w, hw, b, h⟩ := hs
  let r := ‖Z - A‖ + √2 * ‖u‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hproj (v : ℂ) (hv : Z + v ∈ G) (hd : ‖v‖ ≤ √2 * ‖u‖) :
      |(w * (Z + v - A)).re - b| ≤ ε * r := by
    apply h _ hv
    rw [show Z + v - A = Z - A + v by abel]
    exact (norm_add_le _ _).trans (add_le_add_left hd _)
  have h1 : ‖u‖ ≤ √2 * ‖u‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr one_le_two)
  have hp := abs_le.mp (hproj u hc.1 h1)
  have hq := abs_le.mp (hproj (Complex.I * u) hc.2.1
    (by rw [norm_mul, Complex.norm_I, one_mul]; exact h1))
  have ht := abs_le.mp (hproj (u + Complex.I * u) hc.2.2 (diagonal u).le)
  have e : (w * (Z + (u + Complex.I * u) - A)).re =
      (w * (Z + Complex.I * u - A)).re + (w * u).re := by
    rw [← Complex.add_re]
    congr 1
    ring
  have f : (w * (Z + (u + Complex.I * u) - A)).re =
      (w * (Z + u - A)).re - (w * u).im := by
    rw [show w * (Z + (u + Complex.I * u) - A) =
      w * (Z + u - A) + Complex.I * (w * u) by ring]
    simp [sub_eq_add_neg]
  have hx : |(w * u).re| ≤ 2 * ε * r := abs_le.mpr (by constructor <;> linarith only [e,hq,ht])
  have hy : |(w * u).im| ≤ 2 * ε * r := abs_le.mpr (by constructor <;> linarith only [f,hp,ht])
  have hsq : ‖w * u‖ ^ 2 ≤ (√2 * (2 * ε * r)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hx' hy'
    linarith only [hx', hy']
  rw [norm_mul, hw, one_mul] at hsq
  have hlen : ‖u‖ ≤ √2 * (2 * ε * r) :=
    le_of_sq_le_sq hsq (by positivity)
  unfold r at hlen
  linear_combination hlen + 2 * ε * ‖u‖ * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- A nonzero limiting leg gives a square with specified center and radius
via the repository's centered-diagonals criterion. -/
theorem square_of_corners (hc : Corners G Z u) (hz : Z ∈ G) (hu : u ≠ 0) :
    HasCenteredSquare G := by
  apply square_of_centered_diagonals hz hc.1 hc.2.2 hc.2.1
  · rw [add_sub_cancel_left, ← norm_pos_iff, diagonal]
    exact mul_pos (by positivity) (norm_pos_iff.mpr hu)
  · rw [add_sub_cancel_left]
    linear_combination -u * Complex.I_mul_I
  · abel

/-- Under square exclusion extract a collapsing subsequence. No parameter
compactification or connectedness assumption is used. -/
theorem collapsing_subsequence (hG : IsCompact G) (hA : A ∈ G)
    {z v : ℕ → ℂ} (hc : ∀ j, Corners G (z j) (v j))
    (hz : Tendsto z atTop (𝓝 A)) (hno : ¬ HasCenteredSquare G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 0) := by
  obtain ⟨X, hX, φ, hφ, hXlim⟩ := hG.tendsto_subseq
    (x := fun j => z j + v j) (fun j => (hc j).1)
  have hl := hz.comp hφ.tendsto_atTop
  have hv : Tendsto (v ∘ φ) atTop (𝓝 (X - A)) := by
    simpa [Function.comp_def] using hXlim.sub hl
  have hI := hv.const_mul Complex.I
  have hlim : Corners G A (X - A) :=
    ⟨by simpa using hX,
      hG.isClosed.mem_of_tendsto (hl.add hI) (Eventually.of_forall fun j => (hc (φ j)).2.1),
      hG.isClosed.mem_of_tendsto (hl.add (hv.add hI))
        (Eventually.of_forall fun j => (hc (φ j)).2.2)⟩
  have eq : X - A = 0 := by
    by_contra hn
    exact hno (square_of_corners hlim hA hn)
  exact ⟨φ, hφ, eq ▸ hv⟩

/-- The missing vertex approaches A along the fixed chord from B. -/
def Approaches (G : Set ℂ) (A B : ℂ) : Prop :=
  ∃ z v : ℕ → ℂ, Tendsto z atTop (𝓝 A) ∧
    ∀ j, Corners G (z j) (v j) ∧ z j ∈ segment ℝ A B ∧ z j ≠ A

/-- A common finite-scale estimate yields both endpoint constants. -/
private theorem ratio_bound {t l d s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (he : 0 ≤ 1 - 4 * ε)
    (hw : (1 - 4 * ε) * l ≤ 2 * √2 * ε * t)
    (hd : t * d ≤ l * s) :
    (1 - 4 * ε) * d ≤ 2 * √2 * ε * s := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left hd he, mul_le_mul_of_nonneg_right hw hs]

/-- Relative strip widths for a square-free approach. In the second
bound the endpoint is strictly inside the clipping disk. -/
theorem necessary_width (hG : IsCompact G) (hA : A ∈ G) (ha : ‖A‖ ≤ 1)
    (hb : ‖B‖ ≤ 1) (hd : 0 < ‖B - A‖) (hshort : ‖B - A‖ ≤ 1)
    (hlens : EmptyLens G A B) (happ : Approaches G A B)
    (hno : ¬ HasCenteredSquare G) (he : 0 ≤ ε) (hs : ThinAt G A ε) :
    ‖B - A‖ / (4 * (1 + ‖B - A‖)) ≤ ε ∧ (‖A‖ < 1 → 1/6 ≤ ε) := by
  by_cases he' : 0 ≤ 1 - 4 * ε
  swap
  · exact ⟨(div_le_iff₀ (by positivity)).mpr (by nlinarith), fun _ => by linarith⟩
  obtain ⟨z, v, hz, hv⟩ := happ
  obtain ⟨φ, hφ, hφv⟩ := collapsing_subsequence hG hA (fun j => (hv j).1) hz hno
  let t := fun j => ‖z (φ j) - A‖
  let l := fun j => ‖v (φ j)‖
  let d := ‖B - A‖
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t, Function.comp_def] using ((hz.comp hφ.tendsto_atTop).sub_const A).norm
  have hl : Tendsto l atTop (𝓝 0) := by
    simpa [l, Function.comp_def] using hφv.norm
  have tp (j : ℕ) : 0 < t j := norm_pos_iff.mpr (sub_ne_zero.mpr (hv (φ j)).2.2)
  have rr : Tendsto (fun j => t j + √2 * l j) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ht.add (hl.const_mul (√2)), Eventually.of_forall ?_⟩
    exact fun j => add_pos_of_pos_of_nonneg (tp j) (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
  have slim := rr.eventually hs
  have tsmall : ∀ᶠ j in atTop, t j ≤ d / 2 :=
    ht.eventually (ge_mem_nhds (half_pos hd))
  have width : ∀ᶠ j in atTop, (1 - 4 * ε) * l j ≤ 2 * √2 * ε * t j := by
    filter_upwards [slim] with j hj
    exact strip_inequality (hv (φ j)).1 he hj
  have root : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · have bnd : ∀ᶠ j in atTop, (1 - 4 * ε) * (d - t j) ≤
        2 * √2 * ε * (l j + √2) := by
      filter_upwards [width, tsmall] with j w hj
      obtain ⟨hc, hm, -⟩ := hv (φ j)
      have h := adjacent_bound_of_short_cut hlens ha hb hshort hm hj hc.1 hc.2.1
        (by rw [norm_mul, Complex.norm_I, one_mul]) (diagonal _)
      apply ratio_bound (tp j) (add_nonneg (norm_nonneg _) (sqrt_nonneg _)) he' w
      simpa [l, t, d, sq, mul_add, mul_comm] using h
    have lim : (1 - 4 * ε) * (d - 0) ≤ 2 * √2 * ε * (0 + √2) :=
      le_of_tendsto_of_tendsto ((ht.const_sub d).const_mul _)
        ((hl.add_const _).const_mul _) bnd
    apply (div_le_iff₀ (by positivity)).mpr
    change d ≤ ε * (4 * (1 + d))
    linear_combination lim + 2 * ε * root
  · intro ha'
    have zsmall : ∀ᶠ j in atTop, ‖z (φ j)‖ + l j ≤ 1 :=
      ((hz.comp hφ.tendsto_atTop).norm.add hl).eventually
        (ge_mem_nhds (by simpa using ha' : ‖A‖ + 0 < 1))
    have csmall : ∀ᶠ j in atTop, t j + l j < d :=
      (ht.add hl).eventually (gt_mem_nhds (by simpa only [zero_add] using hd : (0:ℝ) + 0 < d))
    have bnd : ∀ᶠ j in atTop, (1 - 4 * ε) * (2 * d - t j) ≤
        2 * √2 * ε * (l j + (d - t j) * √2) := by
      filter_upwards [width, tsmall, zsmall, csmall] with j w hj hj' hj''
      obtain ⟨hc, hm, -⟩ := hv (φ j)
      have h := interior_bound hlens ha hb hm hc.1 hc.2.1
        (by rw [norm_mul, Complex.norm_I, one_mul]) (diagonal _) hj' hj''
      have hdt : 0 ≤ d - t j := by linarith
      apply ratio_bound (tp j) (add_nonneg (norm_nonneg _) (mul_nonneg hdt (sqrt_nonneg _)))
        he' w
      unfold t l d
      linarith only [h]
    have lim : (1 - 4 * ε) * (2 * d - 0) ≤
        2 * √2 * ε * (0 + (d - 0) * √2) :=
      le_of_tendsto_of_tendsto ((ht.const_sub (2 * d)).const_mul _)
        ((hl.add ((ht.const_sub d).mul_const (√2))).const_mul _) bnd
    apply le_of_mul_le_mul_left _ hd
    change d * (1/6) ≤ d * ε
    linear_combination lim / 12 + ε * d / 6 * root

/-- No smoothness away from A is needed. -/
theorem square_of_tangent_approach (hG : IsCompact G) (hA : A ∈ G) (ha : ‖A‖ ≤ 1)
    (hb : ‖B‖ ≤ 1) (hd : 0 < ‖B - A‖) (hshort : ‖B - A‖ ≤ 1)
    (hlens : EmptyLens G A B) (happ : Approaches G A B) (htan : HasTangent G A) :
    HasCenteredSquare G := by
  by_contra hn
  let e := ‖B - A‖ / (4 * (1 + ‖B - A‖))
  have hp : 0 < e := by unfold e; positivity
  have h := (necessary_width hG hA ha hb hd hshort hlens happ hn (half_pos hp).le
    (htan.thinAt (half_pos hp))).1
  exact (not_le.mpr (half_lt_self hp)) h

end SquarePeg.CutFlatness
end
