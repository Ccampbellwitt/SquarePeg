import SquarePeg.ClipRetreat

/-!
# Strict retreat at prescribed ratios of the two arc maxima

The ratio may vary continuously with the center. The upper bound is
pointwise. At the excluded endpoint the second maximum may be taken
at the predicted contact itself.
-/
noncomputable section
namespace SquarePeg.Run.Carrier
open Set Filter Topology Real

variable {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {F : Plane → ℂ} {g : Plane → ℝ}
    {j k : Plane → ℤ} {p q : Plane} {T K : Set Plane}
    (h : Carrier γ ρ F g j k p q T K)
include h

theorem moving_ratio {f : ℝ → ℝ} (cf : Continuous f)
    {b : ℝ} (pb : 0 < b) (lb : ∀ y, b ≤ f y) (ub : ∀ y, f y < √2) :
    ∃ z ∈ K, firstRadius γ (g z) z.2 = f z.2 * otherRadius γ (g z) z.2 ∧
      StrictAt γ (g z) z.1 z.2 := by
  let Φ := fun x y => firstRadius γ x y - f y * otherRadius γ x y
  obtain ⟨L,l,low⟩ := h.scan.lower
  let ε := min L (min (b*L) (L/√2))
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,d,u,left,right⟩ := h.scan.margins e
  have forced : ∃ z ∈ K, Φ (g z) z.2 = 0 ∧ ¬ Stationary γ g z := by
    apply h.nonstationary (Φ := Φ) _ _ d
    · intro x y a t
      have small := left x y a t
      have large := low y
      rw [ecc_eq h.scan.curve h.scan.per a.le (by linarith)] at large
      have big := (le_max_iff.mp large).resolve_left
        (not_le.mpr (small.trans_le (min_le_left ..)))
      exact sub_neg.mpr ((small.trans_le ((min_le_right ..).trans (min_le_left ..))).trans_le
        (mul_le_mul (lb y) big l.le (pb.le.trans (lb y))))
    · intro x y a t
      have small := right x y a t
      have large := low y
      rw [ecc_eq h.scan.curve h.scan.per (by linarith) a.le] at large
      have big := (le_max_iff.mp large).resolve_right
        (not_le.mpr (small.trans_le (min_le_left ..)))
      have r := (lt_div_iff₀ (by positivity : 0 < √2)).mp
        (small.trans_le ((min_le_right ..).trans (min_le_right ..)))
      rw [mul_comm] at r
      have nonneg : 0 ≤ otherRadius γ x y :=
        dist_nonneg.trans (dist_le_radius h.scan.curve _ (t := y)
          ⟨min_le_right ..,le_max_right ..⟩)
      exact sub_pos.mpr ((mul_le_mul_of_nonneg_right (ub y).le nonneg).trans_lt (r.trans_le big))
    · intro v cv
      exact (continuous_radius h.scan.curve cv continuous_snd continuous_snd).sub
        ((cf.comp continuous_snd).mul (continuous_radius h.scan.curve
          (cv.add continuous_const) continuous_snd continuous_snd))
    intro z m t v cv eq
    have gap := h.ratio_gap m (ub z.2) (sub_eq_zero.mp t)
    refine ⟨Φ (g z),?_⟩
    filter_upwards [h.horizontal m cv eq,h.other_horizontal gap cv eq] with y a b
    unfold Φ
    rw [a,b]
  obtain ⟨z,m,t,a⟩ := forced
  have eq := sub_eq_zero.mp t
  exact ⟨z,m,eq,h.strict m (h.ratio_gap m (ub z.2) eq) a⟩

theorem ratios {s : ℝ} (ps : 0 < s) (lt : s < √2) :
    ∃ z ∈ K, firstRadius γ (g z) z.2 = s * otherRadius γ (g z) z.2 ∧
      StrictAt γ (g z) z.1 z.2 :=
  h.moving_ratio continuous_const ps (fun _ => le_rfl) (fun _ => lt)

end SquarePeg.Run.Carrier
