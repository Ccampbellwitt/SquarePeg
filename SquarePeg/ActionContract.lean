import SquarePeg.ActionRange
import Mathlib.Tactic.Positivity

/-!
# How far an action-contracting torus must extend

The angular transfer system and its contact test are inputs. A
contact at any real level may use a different integer translate of
the chosen real action. The estimate is independent of that integer.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set
universe u v

variable {I : Type v} {F : Sweep.{u} I}

structure Angular (F : Sweep I) extends Ends F where
  middle : I
  value : ℝ → Prop
  up : F.cost first middle ≤ 0
  through : F.cost middle last ≤ 0
  clear : ∀ a b, 0 < a → a < b → b < period →
    (∀ r ∈ Icc a b, ¬value r) →
    ∀ h : a ≤ b, Function.Surjective ((F.sys middle).down h)

namespace Angular
variable (A : Angular F) {b M C c : ℝ}

theorem contains (p : 0 < b) (s : 2*b < A.period)
    (l : F.cost A.middle A.first < A.period - b)
    (r : F.cost A.last A.middle < A.period - b) :
    ∃ x ∈ Icc b (A.period - b), A.value x := by
  by_contra! n
  have h : b ≤ A.period - b := by linarith
  exact A.toEnds.two_costs _ p (by linarith) h A.up A.through l (by linarith)
    (A.clear _ _ p (by linarith) (by linarith) n h)

/-- Each lift may have its own period index, positive or negative. -/
def Contracts (C c : ℝ) :=
  ∀ x, A.value x → ∃ (y : ℝ) (k : ℤ), |y| ≤ C ∧ x = c*y + k*A.period

theorem blocked (pc : 0 ≤ c) (lt : c*C < b) (h : A.Contracts C c) :
    ∀ x ∈ Icc b (A.period - b), ¬A.value x := by
  rintro x ⟨lo,hi⟩ hx
  obtain ⟨y,k,e,rfl⟩ := h x hx
  obtain ⟨m,n⟩ := abs_le.mp e
  rcases le_or_gt k 0 with u|u
  · have uk : (k : ℝ) ≤ 0 := by exact_mod_cast u
    linarith [mul_nonpos_of_nonpos_of_nonneg uk A.pos.le,mul_le_mul_of_nonneg_left n pc]
  have uk : (1 : ℝ) ≤ k := by
    exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  linarith [mul_le_mul_of_nonneg_right uk A.pos.le,mul_le_mul_of_nonneg_left m pc]

theorem cost_floor (pc : 0 ≤ c) (pC : 0 ≤ C) (h : A.Contracts C c)
    (small : 2*(c*C) < A.period) :
    A.period - c*C ≤ max (F.cost A.middle A.first) (F.cost A.last A.middle) := by
  by_contra! n
  let k := max (F.cost A.middle A.first) (F.cost A.last A.middle)
  obtain ⟨w,lo,hi⟩ := exists_between
    (show c*C < min (A.period/2) (A.period-k) from lt_min (by linarith) (by unfold k; linarith))
  have half := hi.trans_le (min_le_left _ _)
  have edge := hi.trans_le (min_le_right _ _)
  have l := le_max_left (F.cost A.middle A.first) (F.cost A.last A.middle)
  have r := le_max_right (F.cost A.middle A.first) (F.cost A.last A.middle)
  unfold k at edge
  obtain ⟨x,hx,d⟩ := A.contains (lt_of_le_of_lt (mul_nonneg pc pC) lo)
    (by linarith) (by linarith) (by linarith)
  exact A.blocked pc lo h x hx d

/-- For a quarter-turn both reverse costs are bounded by half
the period times the maximum squared half-length. -/
theorem radius_floor (pc : 0 ≤ c) (pC : 0 ≤ C) (h : A.Contracts C c)
    (small : 2*(c*C) < A.period)
    (l : F.cost A.middle A.first ≤ (A.period/2)*M)
    (r : F.cost A.last A.middle ≤ (A.period/2)*M) :
    2 - 2*(c*C) / A.period ≤ M := by
  have e := (A.cost_floor pc pC h small).trans (max_le l r)
  rw [sub_le_comm,le_div_iff₀ A.pos]
  linarith

end Angular
end SquarePeg.PegScale
