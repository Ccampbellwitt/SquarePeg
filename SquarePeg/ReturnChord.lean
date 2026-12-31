import SquarePeg.ReturnIteration

/-! Algebra for the two later collinear observers on the upper probe.
The connected lifts and first-hit disk are geometric inputs. -/
namespace SquarePeg.ReturnChord

/-- An extreme C of the disk rules out the extension beyond C. -/
theorem beyond_apex (ax ay cx cy wx wy l r2 : ℝ)
    (c : cx^2+cy^2 = r2) (a : ax^2+ay^2 ≤ r2) (w : wx^2+wy^2 ≤ r2)
    (hx : wx = cx+l*(ax-cx)) (hy : wy = cy+l*(ay-cy))
    (d : 0 < (ax-cx)^2+(ay-cy)^2) (outside : l < 0 ∨ 1 < l) : 1 < l := by
  rcases outside with hl | hl
  · exfalso
    have h₁ : 2*(cx*(ax-cx)+cy*(ay-cy))+((ax-cx)^2+(ay-cy)^2) ≤ 0 := by
      nlinarith only [c,a]
    have h₂ := mul_nonneg_of_nonpos_of_nonpos hl.le h₁
    have h₃ : 0 < l*(l-1)*((ax-cx)^2+(ay-cy)^2) :=
      mul_pos (mul_pos_of_neg_of_neg hl (by linarith)) d
    rw [hx,hy] at w
    have e : (cx+l*(ax-cx))^2+(cy+l*(ay-cy))^2-(cx^2+cy^2) =
        l*(2*(cx*(ax-cx)+cy*(ay-cy))+((ax-cx)^2+(ay-cy)^2))+
        l*(l-1)*((ax-cx)^2+(ay-cy)^2) := by ring
    linarith only [e,w,c,h₂,h₃]
  · exact hl

/-- The internal chord observer has a protected angular span. -/
theorem chord_observer_width (b φ : ℝ) (k : ℤ)
    (lo : -135 ≤ φ) (hi : φ ≤ -90) (eq : b = φ + 360*(k:ℝ)) :
    225 ≤ max 180 b - min 0 b := by
  by_cases hk : k ≤ 0
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    have hb : b ≤ -90 := by linarith
    rw [max_eq_left (by linarith),min_eq_right (by linarith)]
    linarith
  · have hk₁ : 1 ≤ k := by omega
    have hk' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk₁
    have hb : 225 ≤ b := by linarith
    rw [max_eq_right (by linarith),min_eq_left (by linarith)]
    linarith

/-- Consequences of the two calibrated three-mark identities. -/
theorem marked_angles (cW cA cY aC aW aY aB : ℝ)
    (sameW : cW = cA) (sameY : cY = cA)
    (sumW : cW-cA+aC-aW+360 = 180)
    (sumY : cY-cA+aC-aY+180 = 180)
    (turn : aB-aC = 270) : aW-aY = 180 ∧ aB-aW = 90 ∧ aB-aY = 270 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

end SquarePeg.ReturnChord
