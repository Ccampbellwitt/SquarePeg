import Mathlib
/-! Coordinate/integer identities for unmarked retargeting. Degree and
geometric compactness remain paper-level. -/
namespace SquarePeg.UnmarkedAspect
theorem diagonal_residual (a b u v : ℝ) :
    (a-b)*(u*b+v*a)-(b+a)*(u*a-v*b) =
      (v-u)*(a^2+b^2) := by ring

theorem diagonal_readout {a b u v : ℝ} (hs : 0 < a^2+b^2) :
    (a-b)*(u*b+v*a)-(b+a)*(u*a-v*b) = 0 ↔ u=v := by
  rw [diagonal_residual]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact (ne_of_gt hs h).elim
  · intro h
    rw [h, sub_self, zero_mul]

theorem exposing_no_extension {c p k z : ℝ}
    (hcp : c < p) (hk : 1 ≤ k)
    (hz : z = c+k*(p-c)) (hmax : z ≤ p) : k=1 := by
  by_contra h
  have hgt : 1 < k := lt_of_le_of_ne hk (Ne.symm h)
  have hm : 0 < (k-1)*(p-c) := mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hcp)
  nlinarith

theorem rectangle_graph {P X Y Z B : ℂ}
    (hp : P=X+B) (hz : Z=Y+B) : P-X-(Z-Y)=0 := by
  rw [hp,hz]
  ring

theorem at_least_one_wide {r b jr jb : ℤ}
    (hn : r ≠ 0) (hb : b = -r)
    (hrj : jr = if 0 < r then r else r+1)
    (hbj : jb = if 0 < b then b else b+1) :
    1-jr ≠ 0 ∨ 1-jb ≠ 0 := by
  split_ifs at hrj hbj <;> omega

theorem both_wide {r b jr jb : ℤ}
    (hn : r ≤ -2 ∨ 2 ≤ r) (hb : b = -r)
    (hrj : jr = if 0 < r then r else r+1)
    (hbj : jb = if 0 < b then b else b+1) :
    1-jr ≠ 0 ∧ 1-jb ≠ 0 := by
  split_ifs at hrj hbj <;> omega
end SquarePeg.UnmarkedAspect
