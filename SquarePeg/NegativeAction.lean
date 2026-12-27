import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Area at every smaller scale from a connected negative set

Here U and V are cumulative integrals, so the action is written
in terms of primitive differences. Only monotonicity and continuity
are used. The existence of a connected set of negative action
reaching the origin is an explicit hypothesis.
-/

noncomputable section
namespace SquarePeg.NegativeAction
open Set

/-- Inner abscissae b and d, followed by the common length p. -/
abbrev Triple := ℝ × ℝ × ℝ

def start (z : Triple) := min z.1 z.2.1
def inside (z : Triple) := max z.1 z.2.1
def finish (z : Triple) := start z + z.2.2

def action (U V : ℝ → ℝ) (z : Triple) : ℝ :=
  U (z.1+z.2.2) - U z.1 + (V (z.2.1+z.2.2) - V z.2.1) -
    (z.2.2 ^ 2 - (z.2.1-z.1) ^ 2) / 2

def deficit (U V : ℝ → ℝ) (k x : ℝ) :=
  (U x - U 0) + (V x - V 0) - (1-k)*x^2/2

def Negative (U V : ℝ → ℝ) (z : Triple) : Prop :=
  0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 < z.2.2 ∧ action U V z < 0

variable {U V : ℝ → ℝ} {S : Set Triple} {z : Triple} {k X : ℝ}

theorem endpoints (h : Negative U V z) (mu : Monotone U) (mv : Monotone V) :
    0 ≤ inside z ∧ inside z < finish z := by
  rcases z with ⟨b,d,p⟩
  obtain ⟨hb,hd,hp,q⟩ := h
  simp only [action] at q
  have j : (d-b)^2 < p^2 := by
    linarith only [q,mu (le_add_of_nonneg_right hp.le : b ≤ b+p),
      mv (le_add_of_nonneg_right hp.le : d ≤ d+p)]
  have a : -p < d-b ∧ d-b < p :=
    abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) hp.le).mp (by simpa only [sq_abs] using j))
  simp only [finish,start,inside]
  refine ⟨hb.trans (le_max_left _ _),?_⟩
  rcases le_total b d with h|h
  · rw [max_eq_right h,min_eq_left h]
    linarith only [a.2]
  · rw [max_eq_left h,min_eq_right h]
    linarith only [a.1]

theorem overlap (mu : Monotone U) (mv : Monotone V) (z : Triple) :
    deficit U V 0 (finish z) + (finish z-inside z)*start z ≤
      deficit U V 0 (inside z) + action U V z := by
  rcases z with ⟨b,d,p⟩
  simp only [action,deficit,finish,start,inside]
  rcases le_total b d with h|h
  · rw [max_eq_right h,min_eq_left h]
    linarith only [mu h,mv (add_le_add_right h p)]
  · rw [max_eq_left h,min_eq_right h]
    linarith only [mv h,mu (add_le_add_right h p)]

theorem decrease (mu : Monotone U) (mv : Monotone V) (h : Negative U V z)
    (hk : 0 ≤ k) (late : k * finish z ≤ start z) :
    deficit U V k (finish z) < deficit U V k (inside z) := by
  have l := sub_pos.mpr (endpoints h mu mv).2
  have b := mul_le_mul_of_nonneg_left late l.le
  have c := mul_nonneg hk (sq_nonneg (finish z-inside z))
  have a := overlap mu mv z
  unfold deficit at a ⊢
  linarith only [a,b,c,h.2.2.2]

/-- No positive location of a running maximum is possible. This
version allows one unrelated negative witness at each endpoint. -/
theorem from_samples (cu : Continuous U) (cv : Continuous V)
    (mu : Monotone U) (mv : Monotone V) (hk : 0 ≤ k) (hX : 0 < X)
    (samples : ∀ x ∈ Ioc (0:ℝ) X, ∃ z, Negative U V z ∧ finish z = x ∧
      k * finish z ≤ start z) :
    deficit U V k X < 0 := by
  have c : Continuous (deficit U V k) := by unfold deficit; fun_prop
  have xx : X ∈ Icc (0:ℝ) X := ⟨hX.le,le_rfl⟩
  obtain ⟨a,ha,top⟩ := isCompact_Icc.exists_isMaxOn ⟨X,xx⟩ c.continuousOn
  have drop (x : ℝ) (hx : x ∈ Ioc (0:ℝ) X) : deficit U V k x < deficit U V k a := by
    obtain ⟨p,hp,e,late⟩ := samples x hx
    obtain ⟨lo,hi⟩ := endpoints hp mu mv
    rw [← e]
    exact (decrease mu mv hp hk late).trans_le (top ⟨lo,hi.le.trans (e.le.trans hx.2)⟩)
  have eq : a = 0 := by
    by_contra ne
    exact (lt_irrefl _) (drop a ⟨ha.1.lt_of_ne (Ne.symm ne),ha.2⟩)
  have lt := drop X ⟨hX,le_rfl⟩
  rw [eq,show deficit U V k 0 = 0 by simp [deficit]] at lt
  exact lt

theorem bound (cu : Continuous U) (cv : Continuous V)
    (mu : Monotone U) (mv : Monotone V) (hk : 0 ≤ k)
    (conn : IsPreconnected S) (approach : ∀ ε > (0:ℝ), ∃ z ∈ S, finish z < ε)
    (neg : ∀ z ∈ S, Negative U V z) (late : ∀ z ∈ S, k * finish z ≤ start z)
    (hz : z ∈ S) (hx : X ∈ Ioc (0:ℝ) (finish z)) :
    U X - U 0 + (V X - V 0) < (1-k)*X^2/2 := by
  have cf : Continuous finish := by unfold finish start; fun_prop
  apply sub_neg.mp
  apply from_samples cu cv mu mv hk hx.1
  intro x h
  obtain ⟨s,hs,small⟩ := approach x h.1
  obtain ⟨p,hp,e⟩ := conn.intermediate_value hs hz cf.continuousOn
    (show x ∈ Icc (finish s) (finish z) from ⟨small.le,h.2.trans hx.2⟩)
  exact ⟨p,neg p hp,e,late p hp⟩

/-- A whole interval of unshifted negative values at the tip.
Membership in the original connected set does not follow. -/
theorem axis (cu : Continuous U) (cv : Continuous V)
    (mu : Monotone U) (mv : Monotone V)
    (conn : IsPreconnected S) (approach : ∀ ε > (0:ℝ), ∃ z ∈ S, finish z < ε)
    (neg : ∀ z ∈ S, Negative U V z) (hz : z ∈ S)
    (hx : X ∈ Ioc (0:ℝ) (finish z)) :
    Negative U V (0,0,X) := by
  have h := bound cu cv mu mv (k := 0) le_rfl conn approach neg (fun q hq => by
    rw [zero_mul]
    exact le_min (neg q hq).1 (neg q hq).2.1) hz hx
  refine ⟨le_rfl,le_rfl,hx.1,?_⟩
  simpa [action,sub_neg] using h

end SquarePeg.NegativeAction
end
