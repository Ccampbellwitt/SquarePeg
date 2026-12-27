import SquarePeg.SaddleData
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # The unique transverse saddle as a continuous function of the mean abscissa -/

noncomputable section
namespace SquarePeg.Saddle
open Set Filter Topology

variable {u v : ℝ → ℝ} {z p q : ℝ}

theorem Strict.le (hu : Strict u) (x y : ℝ) : |u x - u y| ≤ |x - y| := by
  by_cases h : x = y
  · simp [h]
  exact (hu x y h).le

private def step (u v : ℝ → ℝ) (z x : ℝ) : ℝ :=
  (u (z + x) + v (z - x)) / 2

private theorem Data.flip (h : Data u v) : Data v u :=
  ⟨h.cv, h.cu, h.sv, h.su, h.v0, h.u0⟩

private theorem step_strict (h : Data u v) (z : ℝ) : Strict (step u v z) := by
  intro x y hxy
  have ha := h.su (z + x) (z + y) (by intro e; apply hxy; linarith)
  have hb := h.sv (z - x) (z - y) (by intro e; apply hxy; linarith)
  rw [show z + x - (z + y) = x - y by ring] at ha
  rw [show z - x - (z - y) = -(x - y) by ring, abs_neg] at hb
  unfold step
  rw [abs_lt] at ha hb ⊢
  constructor <;> linarith

private theorem step_maps (h : Data u v) (z x : ℝ) (hx : |x| ≤ |z|) :
    |step u v z x| ≤ |z| := by
  have ha := h.su.le (z + x) 0
  have hb := h.sv.le (z - x) 0
  rw [h.u0, sub_zero, sub_zero] at ha
  rw [h.v0, sub_zero, sub_zero] at hb
  have eq : |z + x| + |z - x| = 2 * |z| := by
    rw [abs_le] at hx
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz] at hx ⊢
      rw [abs_of_nonneg (show 0 ≤ z + x by linarith),
        abs_of_nonneg (show 0 ≤ z - x by linarith)]
      ring
    · rw [abs_of_nonpos hz] at hx ⊢
      rw [abs_of_nonpos (show z + x ≤ 0 by linarith),
        abs_of_nonpos (show z - x ≤ 0 by linarith)]
      ring
  unfold step
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

private def res (u v : ℝ → ℝ) (z x : ℝ) : ℝ :=
  x - step u v z (step v u z x)

private theorem increasing (h : Data u v) (z : ℝ) : StrictMono (res u v z) := by
  intro x y hxy
  have hb := step_strict h.flip z y x (ne_of_gt hxy)
  have ha := (step_strict h z).le (step v u z y) (step v u z x)
  have hs := (abs_lt.mp (ha.trans_lt hb)).2
  rw [abs_of_pos (sub_pos.mpr hxy)] at hs
  unfold res
  linarith

private theorem zero_exists (h : Data u v) (z : ℝ) :
    ∃ x : ℝ, x ∈ Icc (-|z|) |z| ∧ res u v z x = 0 := by
  have hu := h.cu
  have hv := h.cv
  have hc : Continuous (res u v z) := by unfold res step; fun_prop
  apply intermediate_value_Icc (neg_le_self (abs_nonneg z)) hc.continuousOn
  have aux : ∀ x, |x| ≤ |z| → |step u v z (step v u z x)| ≤ |z| :=
    fun x hx => step_maps h z _ (step_maps h.flip z x hx)
  have hm := abs_le.mp (aux (-|z|) (by simp))
  have hp := abs_le.mp (aux |z| (by simp))
  simp only [mem_Icc, res]
  constructor <;> linarith

private def i (h : Data u v) (z : ℝ) := (zero_exists h z).choose
private def j (h : Data u v) (z : ℝ) := step v u z (i h z)

private theorem i_zero (h : Data u v) (z : ℝ) : res u v z (i h z) = 0 :=
  (zero_exists h z).choose_spec.2

private theorem continuous_i (h : Data u v) : Continuous (i h) := by
  have hu := h.cu
  have hv := h.cv
  have hc : ∀ x, Continuous (fun z => res u v z x) := by intro x; unfold res step; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hh := increasing h z hx
    rw [i_zero] at hh
    filter_upwards [(hc x).continuousAt.eventually_lt continuousAt_const hh] with y hy
    apply (increasing h y).lt_iff_lt.mp
    rw [i_zero]
    exact hy
  · intro x hx
    have hh := increasing h z hx
    rw [i_zero] at hh
    filter_upwards [continuousAt_const.eventually_lt (hc x).continuousAt hh] with y hy
    apply (increasing h y).lt_iff_lt.mp
    rw [i_zero]
    exact hy

private theorem continuous_j (h : Data u v) : Continuous (j h) := by
  have hu := h.cu
  have hv := h.cv
  have hi := continuous_i h
  unfold j step
  fun_prop

/-- The two transverse coordinates of the unique critical point. -/
def P (h : Data u v) (z : ℝ) := i h z + j h z
def Q (h : Data u v) (z : ℝ) := i h z - j h z

theorem continuous_P (h : Data u v) : Continuous (P h) :=
  (continuous_i h).add (continuous_j h)

theorem continuous_Q (h : Data u v) : Continuous (Q h) :=
  (continuous_i h).sub (continuous_j h)

private theorem critical_iff : Critical u v z p q ↔
    (p + q) / 2 = step u v z ((p - q) / 2) ∧
    (p - q) / 2 = step v u z ((p + q) / 2) := by
  unfold Critical a b c d step
  constructor <;> rintro ⟨hp, hq⟩ <;> constructor <;> linarith

theorem critical (h : Data u v) (z : ℝ) : Critical u v z (P h z) (Q h z) := by
  rw [critical_iff, show (P h z + Q h z) / 2 = i h z by unfold P Q; ring,
    show (P h z - Q h z) / 2 = j h z by unfold P Q; ring]
  exact ⟨sub_eq_zero.mp (i_zero h z), rfl⟩

theorem unique (h : Data u v) (hc : Critical u v z p q) : p = P h z ∧ q = Q h z := by
  obtain ⟨hi,hj⟩ := critical_iff.mp hc
  have he : (p + q) / 2 = i h z := by
    apply (increasing h z).injective
    rw [i_zero]
    unfold res
    rw [← hj, ← hi, sub_self]
  have he' : (p - q) / 2 = j h z := by rw [hj,he]; rfl
  unfold P Q
  constructor <;> linarith

/-- Every critical tuple at positive mean is contained in the
closed interval from zero to twice that mean. -/
theorem extent (h : Data u v) (hc : Critical u v z p q) (hz : 0 ≤ z) :
    a z p q ∈ Icc (0:ℝ) (2*z) ∧ b z p q ∈ Icc (0:ℝ) (2*z) ∧
    d z p q ∈ Icc (0:ℝ) (2*z) ∧ c z p q ∈ Icc (0:ℝ) (2*z) := by
  obtain ⟨rfl,rfl⟩ := unique h hc
  have hi : |i h z| ≤ |z| := abs_le.mpr (zero_exists h z).choose_spec.1
  have hj : |j h z| ≤ |z| := step_maps h.flip z _ hi
  rw [abs_of_nonneg hz,abs_le] at hi hj
  simp only [a,b,d,c,P,Q,mem_Icc]
  rcases hi with ⟨l,r⟩
  rcases hj with ⟨m,n⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem origin (h : Data u v) : P h 0 = 0 ∧ Q h 0 = 0 := by
  have hc : Critical u v 0 0 0 := by simp [Critical, a, b, c, d, h.u0, h.v0]
  exact ⟨(unique h hc).1.symm, (unique h hc).2.symm⟩

end SquarePeg.Saddle
end
