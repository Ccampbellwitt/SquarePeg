import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A phase with very widely separated turns near the unit circle

The variable q is the excess of the squared radius over one.
The estimates are stable under a nondecreasing contraction of the
phase, for example flattening the two ends of a long finite piece.
-/

noncomputable section
namespace SquarePeg.Hollow
open Real

def height (q : ℝ) := 1 + log (1 + 1/q)

def twist (q : ℝ) := - log (height q) / 100

/-- The constants only concern pairs of positive squared-radius offsets. -/
def Slower (f : ℝ → ℝ) : Prop :=
  ∀ {a b : ℝ}, 0 < b → b ≤ a → 0 ≤ f a - f b ∧ f a - f b ≤ twist a - twist b

variable {a b c : ℝ} {f : ℝ → ℝ}

theorem one_le_height (ha : 0 < a) : 1 ≤ height a := by
  have h : 1 ≤ 1+1/a := by linarith [one_div_pos.mpr ha]
  unfold height
  linarith [log_nonneg h]

theorem height_pos (ha : 0 < a) : 0 < height a := lt_of_lt_of_le zero_lt_one (one_le_height ha)

theorem height_anti (hb : 0 < b) (hba : b ≤ a) : height a ≤ height b := by
  have ha := hb.trans_le hba
  have he : 1+1/a ≤ 1+1/b := by linarith [one_div_le_one_div_of_le hb hba]
  exact add_le_add_left (log_le_log (by positivity) he) _

theorem slower_twist : Slower twist := by
  intro a b hb h
  refine ⟨?_,le_rfl⟩
  have hu := log_le_log (height_pos (hb.trans_le h)) (height_anti hb h)
  unfold twist
  linarith

theorem Slower.compose (hf : Slower f) {g : ℝ → ℝ}
    (hg : ∀ u v, u ≤ v → 0 ≤ g v - g u ∧ g v - g u ≤ v - u) :
    Slower (g ∘ f) := by
  intro a b hb h
  obtain ⟨hl,hu⟩ := hf hb h
  obtain ⟨h₀,h₁⟩ := hg _ _ (sub_nonneg.mp hl)
  exact ⟨h₀,h₁.trans hu⟩

private theorem log_step {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    log y - log x ≤ y - x := by
  have h : 0 < x := by linarith
  have h' : 0 < y := by linarith
  rw [← log_div h'.ne' h.ne']
  apply (log_le_sub_one_of_pos (div_pos h' h)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ h]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem Slower.short (hf : Slower f) (hb : 0 < b) (hba : b ≤ a) :
    100 * b * (f a - f b) ≤ a - b := by
  have ha := hb.trans_le hba
  have hu := (hf hb hba).2
  unfold twist at hu
  have l := log_step (one_le_height ha) (height_anti hb hba)
  have hv : 100 * (f a - f b) ≤ height b - height a := by linarith
  have hm : height b - height a ≤ log (a/b) := by
    unfold height
    rw [add_sub_add_left_eq_sub,← log_div (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hb]
    field_simp
    linarith
  have hx := ((hv.trans hm).trans (log_le_sub_one_of_pos (div_pos ha hb)))
  rw [le_sub_iff_add_le,le_div_iff₀ hb] at hx
  linarith

/-- Any half turn moves from a level far below the square of the
larger normalized excess. -/
theorem Slower.long (hf : Slower f) (hc : 0 < c) (hca : c ≤ a)
    (ht : π < f a - f c) : 16 * c * (1+a)^2 < a^2 := by
  have ha := hc.trans_le hca
  have hl := (hf hc hca).2
  unfold twist at hl
  have hs : 300 < log (height c) - log (height a) := by linarith [Real.pi_gt_three]
  have hstrong : 300 * height a < height c := by
    rw [← log_div (height_pos hc).ne' (height_pos ha).ne'] at hs
    have h := hs.trans_le (log_le_sub_one_of_pos (div_pos (height_pos hc) (height_pos ha)))
    exact (lt_div_iff₀ (height_pos ha)).mp (by linarith)
  have hv : log (17 * (1+1/a)^2) < log (1+1/c) := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    norm_num only [Nat.cast_ofNat]
    unfold height at hstrong
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 17 by norm_num),
      log_nonneg (show 1 ≤ 1 + 1/a by linarith [one_div_pos.mpr ha])]
  have he : 17 * (1+1/a)^2 < 1+1/c :=
    lt_of_not_ge (fun h => (not_le_of_gt hv) (log_le_log (by positivity) h))
  have hk : 16 * (1 + 1/a)^2 < 1/c := by
    nlinarith [one_div_pos.mpr ha]
  have h₀ : 1+1/a = (1+a)/a := by field_simp; ring
  rw [h₀,div_pow,← mul_div_assoc] at hk
  rw [div_lt_div_iff₀ (by positivity) hc] at hk
  linarith

end SquarePeg.Hollow
