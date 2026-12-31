import Mathlib

/-! Lift-order and signed collar bookkeeping for globally protected
observers. The paper supplies continuous lifts, clopen selections,
ordinary localized degree and the absence of geometric walls. -/

namespace SquarePeg.ProtectedObserverOrder

theorem short_gap_order {u v g : ℝ} (hg : 0 < g) (hs : g < 1/2)
    (hc : |v-u| < 1/2) (wrap : v-u=g ∨ v-u=g-1) : u < v := by
  rcases wrap with h | h
  · linarith
  · have hb := (abs_lt.mp hc).1
    linarith

theorem long_gap_order {u v g : ℝ} (hg : g < 1) (hl : 1/2 < g)
    (hc : |v-u| < 1/2) (wrap : v-u=g ∨ v-u=g-1) : v < u := by
  rcases wrap with h | h
  · have hb := (abs_lt.mp hc).2
    linarith
  · linarith

theorem low_sector {x y z : ℝ} (hyz : y < z) (hzx : z < x) :
    y < x ∧ y < z ∧ z < x := ⟨hyz.trans hzx,hyz,hzx⟩

theorem high_x_sector {x y z : ℝ} (hzx : z < x) (hxy : x < y) :
    ¬ y < x ∧ ¬ y < z ∧ z < x := by
  exact ⟨not_lt_of_ge hxy.le,not_lt_of_ge (hzx.trans hxy).le,hzx⟩

theorem high_y_sector {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    ¬ y < x ∧ y < z ∧ ¬ z < x := by
  exact ⟨not_lt_of_ge hxy.le,hyz,not_lt_of_ge (hxy.trans hyz).le⟩

/-- Zero high charge and opposite low totals yield opposite nonzero cap
differences, given an odd low charge. -/
theorem protected_low_nonzero {i0 e0 i1 e1 : ℤ}
    (hi1 : i1=0) (he1 : e1=0) (hcancel : i0+e0=0)
    (hodd : i0%2=1) :
    i0-i1 ≠ 0 ∧ e0-e1 ≠ 0 ∧ i0-i1 = -(e0-e1) := by omega

theorem remaining_role_charge {low allowed blocked : ℤ}
    (balance : low-allowed-blocked=0) (sector : low-allowed=0)
    (oddLow : low%2=1) : blocked=0 ∧ allowed%2=1 := by omega

/-- Only the integer factor, not a construction of Brouwer degree. -/
theorem negative_fiber_odd {d : ℤ} (hd : d%2=1) :
    (-1 : ℤ)*d ≠ 0 ∧ ((-1 : ℤ)*d)%2=1 := by omega

end SquarePeg.ProtectedObserverOrder
