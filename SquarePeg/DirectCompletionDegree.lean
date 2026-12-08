import SquarePeg.ExactPhaseDefect

namespace SquarePeg

/-- Coordinates of the two remaining vertices after fixing an adjacent pair. -/
theorem completionGate_square_equations
    (s u0 u1 u2 u3 e0 e1 e2 e3 : ℝ) :
    ((u3-u0 = -(e1-e0)) ∧
      (e3-e0 = u1-u0) ∧
      (e2-u1 = -(e1-e0)) ∧
      (u2-e1 = u1-u0)) ↔
    ((u0 = e2+e1-e3) ∧
      (u1 = e2+e1-e0) ∧
      (u2 = e1+e3-e0) ∧
      (u3 = e2+e0-e3)) := by
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem completionGate_three_error (a b c e : ℝ)
    (ha : |a| ≤ e) (hb : |b| ≤ e) (hc : |c| ≤ e) :
    |a+b-c| ≤ 3*e := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  have h3 := abs_le.mp hc
  apply abs_le.mpr
  constructor <;> linarith

theorem completionGate_side_bound (s u0 u1 e0 e3 e : ℝ)
    (h : u1-u0 = e3-e0) (ha : |e0| ≤ e) (hb : |e3| ≤ e) :
    s+u1-u0 ≥ s-2*e := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  linarith

/-- Uniform endpoint and defining-function error budget. -/
theorem completionDegree_error_budget (a b c E K : ℝ)
    (ha : a ≤ K*E) (hb : b ≤ E) (hc : c ≤ E) :
    a+b+c ≤ (K+2)*E := by nlinarith

theorem completionDegree_noncollapse (s err a b d : ℝ)
    (ha : a ≤ err) (hb : b ≤ err) (h : s ≤ d+a+b) :
    s-2*err ≤ d := by linarith

theorem completionDegree_sign_transfer (x y margin err : ℝ)
    (hx : margin ≤ x) (he : |y-x| ≤ err) (hm : err < margin) :
    0 < y := by
  have hh := abs_le.mp he
  linarith

theorem completionDegree_lipschitz_margin (L : ℝ)
    (h : 2*L+L^2 < 1) : 0 < 1-2*L-L^2 := by linarith

theorem completionDegree_microscopic_sign (e D T d : ℝ)
    (he : 0 ≤ e) (hD : 4*e < D) (hT : T ≤ -D)
    (hd : d ≥ -4*e) : 0 < d-T := by linarith

end SquarePeg
