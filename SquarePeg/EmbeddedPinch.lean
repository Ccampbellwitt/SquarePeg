import SquarePeg.TwoArcWinding
import SquarePeg.CommonWinding

/-!
# Winding dichotomy for two genuine contacts and a clear open segment

The arc endpoints must be real contacts separated by strictly less than
one period. The segment between them can run in either direction. Its
open part avoids the whole curve, so both complementary loops are simple.
-/

noncomputable section
namespace SquarePeg.EmbeddedPinch
open Set Real Mirror SidePasting Transport Encounter PocketContactOrder
  PinchLoopLinking CommonWinding TwoArcWinding
open scoped unitInterval

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ} {T : Set Triple}

theorem segPoint_injective (A : Reading) : Function.Injective (segPoint A) := by
  have hn : P * A.R - P ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    apply A.ne
    exact mul_left_cancel₀ P_ne (show P * A.R = P * 1 by rw [e, mul_one])
  intro x y h
  unfold segPoint at h
  exact Complex.ofReal_injective (mul_right_cancel₀ hn (add_left_cancel h))

private lemma between {a b t : ℝ} (hne : a ≠ b) (ht : t ∈ Ioo (0:ℝ) 1) :
    a + t * (b - a) ∈ Ioo (min a b) (max a b) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le, max_eq_right h.le]
    have h₁ := mul_pos ht.1 (sub_pos.mpr h)
    have h₂ := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h)
    constructor <;> linarith
  · rw [min_eq_right h.le, max_eq_left h.le]
    have h₁ := mul_pos ht.1 (sub_pos.mpr h)
    have h₂ := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h)
    constructor <;> linarith

/-- A genuine curve arc and the straight chord have a shared orientation
from the first contact to the second, regardless of their segment order. -/
theorem simple {x y τx τy : ℝ} (hxy : x < y) (hyx : y < x+1)
    (ex : A.γ x = segPoint A τx) (ey : A.γ y = segPoint A τy)
    (clear : ∀ t ∈ Ioo (min τx τy) (max τx τy), segPoint A t ∉ range A.γ) :
    Simple (arc A.γ x y) (arc (segPoint A) τx τy) := by
  have hne : τx ≠ τy := by
    intro e
    exact A.inj x y hxy hyx (by rw [ex, ey, e])
  have inj : InjOn A.γ (Icc x y) := by
    intro p hp q hq he
    rcases lt_trichotomy p q with h|h|h
    · exact (A.inj p q h (by linarith [hp.1,hq.2]) he).elim
    · exact h
    · exact (A.inj q p h (by linarith [hq.1,hp.2]) he.symm).elim
  let G := fun t : ℝ => segPoint A (τx + t * (τy - τx))
  have cg : Continuous G :=
    continuous_segPoint.comp (continuous_const.add (continuous_id.mul continuous_const))
  have ig : InjOn G (Icc 0 1) := by
    intro p _ q _ e
    have he : τx + p * (τy - τx) = τx + q * (τy - τx) :=
      segPoint_injective A e
    exact mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) (add_left_cancel he)
  have g0 : A.γ x = G 0 := by simpa [G] using ex
  have g1 : A.γ y = G 1 := by
    unfold G
    rw [one_mul, show τx + (τy - τx) = τy by ring, ey]
  have hG : arc G 0 1 = arc (segPoint A) τx τy := by
    funext t
    simp [arc,G]
  rw [← hG]
  apply simple_arcs hxy zero_lt_one A.cg cg inj ig g0 g1
  intro p hp q hq e
  rcases hq.1.eq_or_lt with he|hl
  · exact Or.inl ⟨inj hp ⟨le_rfl,hxy.le⟩ (e.trans
      ((congrArg G he.symm).trans g0.symm)), he.symm⟩
  rcases hq.2.eq_or_lt with he|hu
  · exact Or.inr ⟨inj hp ⟨hxy.le,le_rfl⟩ (e.trans
      ((congrArg G he).trans g1.symm)), he⟩
  exact (clear _ (between hne ⟨hl,hu⟩) ⟨p,e⟩).elim

/-- The individual winding bound under actual contact hypotheses. -/
theorem commonWind_mem {x y τx τy : ℝ} (hxy : x < y) (hyx : y < x+1)
    (hx : τx ∈ Ioo (0:ℝ) 1) (hy : τy ∈ Ioo (0:ℝ) 1)
    (ex : A.γ x = segPoint A τx) (ey : A.γ y = segPoint A τy)
    (clear : ∀ t ∈ Ioo (min τx τy) (max τx τy), segPoint A t ∉ range A.γ) :
    commonWind A x y τx τy ∈ ({-1,0,1} : Set ℝ) := by
  have hs := simple hxy hyx ex ey clear
  have off : P ∉ range (arc A.γ x y) ∪ range (arc (segPoint A) τx τy) := by
    rintro (⟨t,ht⟩|⟨t,ht⟩)
    · exact (A.off (x + t.val * (y - x))).1 ht
    · have hp : 0 < τx + t.val * (τy - τx) := by
        rcases t.2.1.eq_or_lt with h|h
        · rw [← h, zero_mul, add_zero]
          exact hx.1
        · have h₁ := mul_nonneg (sub_nonneg.mpr t.2.2) hx.1.le
          have h₂ := mul_pos h hy.1
          linarith
      change segPoint A (τx + t.val * (τy - τx)) = P at ht
      exact hp.ne' (segPoint_injective A (ht.trans (segPoint_zero (A := A)).symm))
  have hm := hs.mem off
  change (change (arcPath A x y P) - change (segReturn A τy τx P)) /
    (2 * π) ∈ ({-1,0,1} : Set ℝ) at hm
  unfold commonWind pinchWind
  rw [segReturn_change_P hx hy, add_zero]
  rwa [segReturn_change_P hy hx, sub_zero] at hm

/-- The two pinch loops have complementary winding zero and one. This uses
the two genuine contacts and open-chord clearance, with no blanket winding
assumption on arbitrary arcs. -/
theorem dichotomy (u : UnitPair A k b s d T) {x y τx τy : ℝ}
    (hxy : x < y) (hyx : y < x+1)
    (hx : τx ∈ Ioo (0:ℝ) 1) (hy : τy ∈ Ioo (0:ℝ) 1)
    (ex : A.γ x = segPoint A τx) (ey : A.γ y = segPoint A τy)
    (clear : ∀ t ∈ Ioo (min τx τy) (max τx τy), segPoint A t ∉ range A.γ) :
    (commonWind A x y τx τy = 1 ∧ commonWind A y (x+1) τy τx = 0) ∨
    (commonWind A x y τx τy = 0 ∧ commonWind A y (x+1) τy τx = 1) := by
  have hsum := commonWind_add_complementary u (x := x) (y := y) hx hy
  have h₁ := commonWind_mem hxy hyx hx hy ex ey clear
  have h₂ := commonWind_mem hyx (by linarith : x+1 < y+1) hy hx ey
    ((u.calibrated.periodic x).trans ex)
    (by rw [min_comm τy τx, max_comm τy τx]; exact clear)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  rcases h₁ with h|h|h <;> rcases h₂ with h'|h'|h' <;>
    rw [h,h'] at hsum ⊢ <;> norm_num at hsum ⊢

end SquarePeg.EmbeddedPinch
