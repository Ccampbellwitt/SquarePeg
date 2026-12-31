import Mathlib

/-! Integer and affine ingredients of the broken-chord marker ladder.
Actual winding, compactness, ordinary degree, and geometry are paper inputs. -/
namespace SquarePeg.BrokenChord
open Complex

theorem fiber_reindex {σ N q ell a b : ℤ}
    (h : a+b=1-σ-N-ell) :
    (if 1-q≤ell then (1:ℤ) else 0) -
      (if 1-N-σ≤ell then 1 else 0) =
      (if a+b≤q-N-σ then 1 else 0) -
      (if a+b≤0 then 1 else 0) := by
  have hf : (1-q≤ell) ↔ (a+b≤q-N-σ) := by omega
  have hi : (1-N-σ≤ell) ↔ (a+b≤0) := by omega
  split_ifs <;> omega

theorem narrow_exterior_fiber (s : ℤ) :
    (if s≤ -1 then (1:ℤ) else 0) -
      (if s≤0 then 1 else 0) =
      (if s=0 then -1 else 0) := by
  split_ifs <;> omega

theorem split_sum {σ u N ell a b p r α β : ℤ}
    (hu : 2*u=1-σ) (h1 : a+p+α=u) (h2 : b+r+β=u)
    (hy : p+r=N) (hm : α+β=ell) :
    a+b=1-σ-N-ell := by omega

theorem split_protection {a p α : ℤ} (h : a+p+α=0) (ha : a≠0) :
    p≠0 ∨ α≠0 := by omega

theorem nonzero_old_y {N ell : ℤ} (h : N+ell=0) (hn : N≠0) :
    ell≠0 := by omega

theorem marker_support_prediction {x y z w m lam : ℝ}
    (hl : 0 < lam) (hu : lam < 1)
    (hs : x + z = y + w) (hm : m = y + lam * (w - y))
    (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (hn : ¬ (x = m ∧ y = m ∧ z = m)) : m < w := by
  by_contra! hw
  have e : (1-lam)*(m-y)+lam*(m-w)=0 := by nlinarith [hm]
  have ha := mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hy)
  have hb := mul_nonneg hl.le (sub_nonneg.mpr hw)
  have ey : y=m := by
    by_contra hne
    have hlt : y < m := lt_of_le_of_ne hy hne
    have hp := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hlt)
    linarith
  have ew : w=m := by
    by_contra hne
    have hlt : w < m := lt_of_le_of_ne hw hne
    have hp := mul_pos hl (sub_pos.mpr hlt)
    linarith
  apply hn
  constructor
  · linarith
  constructor
  · exact ey
  · linarith

theorem midpoint_children {X Y Z M : ℂ}
    (h : X-Y=I*(Z-Y)) (hm : M=(X+Z)/2) :
    Y-M=I*(X-M) ∧ Z-M=I*(Y-M) := by
  rw [hm]
  constructor
  · linear_combination -((1+I)/2)*h+((Y-Z)/2)*Complex.I_mul_I
  · linear_combination ((I-1)/2)*h+((Z-Y)/2)*Complex.I_mul_I

end SquarePeg.BrokenChord
