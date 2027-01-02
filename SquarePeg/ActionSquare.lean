import SquarePeg.SquareReplacement
import SquarePeg.ActionBand

/-!
# A lower bound on the side measured in mesh units

For a square with action separated from the period lattice, the
two signed areas from either pair of opposite sides cannot both
be small. On a polygon the bounds on their magnitudes come from
counting lattice crossings along a segment.
-/
noncomputable section
namespace SquarePeg.PegScale
open Hollow

variable {x y z t : V} {s e d R : ℝ}

theorem sum_cross (h : Quad x y z t) :
    cross x y + cross t z = level (y-x) := by
  simp only [cross,level,Prod.fst_sub,Prod.snd_sub,h.tx,h.ty,h.zx,h.zy]
  ring

theorem level_le_dist (x y : V) : level (y-x) ≤ 2 * dist x y ^ 2 := by
  rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [level,Prod.fst_sub,Prod.snd_sub]
  have h₁ : (y.1 - x.1)^2 ≤ max |y.1-x.1| |y.2-x.2| ^ 2 := by
    rw [← sq_abs (y.1-x.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  have h₂ : (y.2 - x.2)^2 ≤ max |y.1-x.1| |y.2-x.2| ^ 2 := by
    rw [← sq_abs (y.2-x.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  linarith

/-- Each chosen arc integral is the sum of a chord determinant
and the signed area enclosed by the arc with its closing chord. -/
def Gap (x y z t : V) (a b e : ℝ) : Prop :=
  e ≤ |a + cross x y / 2 + (b + cross t z / 2)|

variable {a b : ℝ}

theorem Gap.cost (h : Gap x y z t a b e) (q : Quad x y z t) :
    e ≤ |a| + |b| + dist x y ^ 2 := by
  have he : a + cross x y / 2 + (b + cross t z / 2) =
      (a+b) + level (y-x)/2 := by linarith [sum_cross q]
  unfold Gap at h
  rw [he] at h
  apply h.trans
  have hh := abs_add_le (a+b) (level (y-x)/2)
  rw [abs_of_pos (half_pos q.side_pos)] at hh
  linarith [abs_add_le a b,level_le_dist x y]

theorem Gap.large_arc (h : Gap x y z t a b e) (q : Quad x y z t)
    (hsmall : dist x y ^ 2 ≤ e/2) : e/4 ≤ |a| ∨ e/4 ≤ |b| := by
  by_contra! hn
  linarith [h.cost q,hn.1,hn.2]

/-- The metric on the product is the maximum norm. A Euclidean
segment of maximum-norm length s crosses at most 4s/d plus a
fixed number of grid lines of spacing d/2. -/
def latticeBound (s d R : ℝ) := (5+4*(s/d)) * R^2

theorem Gap.mesh (h : Gap x y z t a b e) (q : Quad x y z t)
    (hd : 0 < d) (hr : dist x y ≤ R)
    (ha : |a| ≤ latticeBound (dist x y) d R) (hb : |b| ≤ latticeBound (dist x y) d R) :
    e * d ≤ (11*d+8*dist x y)*R^2 := by
  have h₀ := h.cost q
  have hl := pow_le_pow_left₀ dist_nonneg hr 2
  have he : e ≤ 2*latticeBound (dist x y) d R + R^2 := by linarith
  apply (mul_le_mul_of_nonneg_right he hd.le).trans
  unfold latticeBound
  apply le_of_eq
  field_simp
  ring

theorem Gap.shrink (h : Gap x y z t a b e) (q : Quad x y z t)
    (hd : 0 < d) (hr : dist x y ≤ R)
    (ha : |a| ≤ latticeBound (dist x y) d R) (hb : |b| ≤ latticeBound (dist x y) d R)
    (hR : 22*R^2 ≤ e) : e * d ≤ 16*dist x y*R^2 := by
  linarith [h.mesh q hd hr ha hb, mul_le_mul_of_nonneg_right hR hd.le]

end SquarePeg.PegScale
