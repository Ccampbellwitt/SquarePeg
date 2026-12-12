import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquarePeg

/-- A pair of marked starts is close by the two-band transfer.
Include the radial excursions on both sides in the child. -/
theorem marked_span (T d a b x y : ℝ) (hT : 1 ≤ T) (hd : 0 < d)
    (hgap : b-a < 6300*T*d) (hx : a-d ≤ x) (hy : y ≤ b+d) :
    8*(y-x) < 100000*T*d := by
  nlinarith [mul_le_mul_of_nonneg_right hT hd.le]

/-- A gap spanning a quarter of the parent cannot stay inside the
marked hull padded by a sixteenth on each side. -/
theorem inherited_gap (l u a b L : ℝ) (hspan : L/4 ≤ u-l)
    (hhull : b-a < L/8) : l < a-L/16 ∨ b+L/16 < u := by
  by_cases h : l < a-L/16
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Iterating a bound on the discarded oscillation, with a uniform
bound K on the number of pieces discarded per step. -/
theorem concentration_loss (H : ℕ → ℝ) (K A c : ℝ) (n : ℕ)
    (step : ∀ j < n, H j ≤ H (j+1) + K*(A+2*c*j)) :
    H 0 ≤ H n + K*(n*A+c*n*((n:ℝ)-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have last := step n (Nat.lt_succ_self n)
    rw [Nat.cast_succ]
    linarith only [prev, last]

/-- If half the initial oscillation survives in at most 2P+1
passages, the largest oscillation cannot fall below this threshold. -/
theorem surviving_range (H E P W : ℝ) (hp : 0 ≤ P)
    (hloss : E ≤ H/2) (h : H ≤ (2*P+1)*W+E) :
    H/(4*P+2) ≤ W := by
  apply (div_le_iff₀ (by linarith : 0 < 4*P+2)).2
  linarith

theorem crossing_cost (N V d H K : ℝ) (hd : 0 < d) (hk : 0 < K)
    (hv : N*d ≤ V) (hh : H < (N+1)*K) : H < (V/d+1)*K := by
  have hn := (le_div_iff₀ hd).2 hv
  exact lt_of_lt_of_le hh (mul_le_mul_of_nonneg_right (by linarith) hk.le)

end SquarePeg
