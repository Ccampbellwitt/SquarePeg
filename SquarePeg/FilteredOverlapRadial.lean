import SquarePeg.FilteredBarcode

namespace SquarePeg

/-! Scalar and additive support for the filtered gluing and radial endpoint
arguments. No geometric Floer exact sequence is constructed here. -/

theorem overlap_correct_cycle {D K : Type*} [AddCommGroup D] [AddCommGroup K]
    (d : D →+ D) (q : D →+ K) (z u : D)
    (hq : q (d u) = q z) (hz : d z = 0) (hu : d (d u) = 0) :
    q (z-d u) = 0 ∧ d (z-d u) = 0 := by
  constructor
  · rw [map_sub, hq, sub_self]
  · rw [map_sub, hz, hu, sub_self]

theorem overlap_depth_bounds (depth defect alpha beta : ℝ)
    (hl : defect ≤ depth) (hu : depth ≤ defect+alpha+beta) :
    0 ≤ depth-defect ∧ depth-defect ≤ alpha+beta := by
  exact ⟨by linarith, by linarith⟩

theorem overlap_action_budget (t depth E fa fTu : ℝ)
    (ha : fa ≤ t) (hT : fTu ≤ t+depth-E) :
    max fa fTu ≤ t+max 0 (depth-E) := by
  have h₀ : (0:ℝ) ≤ max 0 (depth-E) := le_max_left _ _
  have h₁ : depth-E ≤ max 0 (depth-E) := le_max_right _ _
  apply max_le <;> linarith

theorem overlap_gap_squeeze (depth defect eps E : ℝ)
    (hn : 0 ≤ defect)
    (hu : depth ≤ defect+eps)
    (hd : defect ≤ max 0 (depth-E))
    (he : eps < E) :
    depth ≤ eps ∧ defect = 0 := by
  have hlt : depth < E := by
    by_contra h
    have hge : E ≤ depth := le_of_not_gt h
    rw [max_eq_right (by linarith : 0 ≤ depth-E)] at hd
    linarith
  rw [max_eq_left (by linarith : depth-E ≤ 0)] at hd
  exact ⟨by linarith, by linarith⟩

theorem overlap_end_contradiction (depth defect eps E Ec : ℝ)
    (hn : 0 ≤ defect) (hu : depth ≤ defect+eps)
    (hd : defect ≤ max 0 (depth-E)) (he : eps < E)
    (hc : Ec/2 ≤ depth) (hs : eps < Ec/2) : False := by
  have hh := overlap_gap_squeeze depth defect eps E hn hu hd he
  linarith [hh.1]

theorem overlap_balanced_constants (a b c d k : ℝ) :
    (a+k)-(b+k)+(c+k)-(d+k) = a-b+c-d := by ring

theorem overlap_shift_arithmetic (t alpha beta : ℝ) :
    t+(alpha+beta)/2+(alpha-beta)/2 = t+alpha ∧
    t+(alpha+beta)/2-(alpha-beta)/2 = t+beta := by
  constructor <;> ring

theorem overlap_rank_difference (v k w : ℕ)
    (hw : w ≤ k) (hk : k ≤ v) :
    (v-w)-(k-w) = v-k := by omega

theorem overlap_long_bar (globalLen overlapLen alpha beta E : ℝ)
    (hg : E/2 ≤ globalLen) (hm : globalLen ≤ overlapLen+alpha+beta) :
    E/2-alpha-beta ≤ overlapLen := by linarith

theorem overlap_chain_drop (a b delta : ℝ)
    (hd : 0 ≤ delta) (h₁ : a ≤ b+delta) (h₂ : b ≤ a+delta) :
    delta ≤ max a b+delta-a ∧ max a b+delta-a ≤ 2*delta ∧
    delta ≤ max a b+delta-b ∧ max a b+delta-b ≤ 2*delta := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [max_eq_left h]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem overlap_chain_height (L delta localDepth globalDepth defect : ℝ)
    (hl : localDepth=delta) (hg : globalDepth=L+delta)
    (ho : defect=L) :
    globalDepth=defect+localDepth := by linarith

theorem overlap_partition_tail (total tail : ℝ)
    (h : total ≤ tail) (hsmall : tail ≤ 0) (hn : 0 ≤ total) :
    total=0 := by linarith

theorem overlap_triangle_product (x y : ℝ) :
    2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem radial_endpoint_good (B C W V₁ V₂ M : ℝ)
    (hw : 0 ≤ W) (hB : B ≤ C*W^2+W/2*(V₁+V₂))
    (h₁ : V₁ ≤ M) (h₂ : V₂ ≤ M) :
    B ≤ C*W^2+W*M := by
  have hh : V₁+V₂ ≤ 2*M := by linarith
  have hw' : 0 ≤ W/2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hh hw'
  linarith

theorem radial_endpoint_defect (B C W V₁ V₂ delta : ℝ)
    (hw : 0 < W) (hB : B ≤ C*W^2+W/2*(V₁+V₂))
    (hd : delta ≤ B) (hc : C*W^2 ≤ delta/2) :
    delta ≤ W*(V₁+V₂) := by linarith

theorem radial_endpoint_one_large (W V₁ V₂ delta : ℝ)
    (hw : 0 ≤ W) (h : delta ≤ W*(V₁+V₂)) :
    delta ≤ 2*W*max V₁ V₂ := by
  have hsum : V₁+V₂ ≤ 2*max V₁ V₂ := by
    linarith [le_max_left V₁ V₂, le_max_right V₁ V₂]
  have hm := mul_le_mul_of_nonneg_left hsum hw
  linarith

theorem radial_endpoint_markov (measure threshold integral bound : ℝ)
    (ht : 0 < threshold) (h : measure*threshold ≤ integral)
    (hi : integral ≤ bound) :
    measure ≤ bound/threshold := by
  apply (le_div_iff₀ ht).2
  linarith

theorem radial_four_error (e₁ e₂ e₃ e₄ bound chord total : ℝ)
    (h₁ : e₁ ≤ bound) (h₂ : e₂ ≤ bound)
    (h₃ : e₃ ≤ bound) (h₄ : e₄ ≤ bound)
    (ht : total ≤ e₁+e₂+e₃+e₄+chord) :
    total ≤ 4*bound+chord := by linarith

end SquarePeg
