import Mathlib

/-!
# Configuration-space square defects

Polynomial identities for four planar points. These results are purely
algebraic: they do not assert that every Jordan curve contains a square.
The cyclic relabeling operation changes the sign of the midpoint and
diagonal defects.
-/

namespace SquarePeg

/-- The x-coordinate of the opposite-midpoint defect. -/
def midpointX (x₀ x₁ x₂ x₃ : ℝ) : ℝ := x₀ + x₂ - x₁ - x₃

/-- The y-coordinate of the opposite-midpoint defect. -/
def midpointY (y₀ y₁ y₂ y₃ : ℝ) : ℝ := y₀ + y₂ - y₁ - y₃

/-- The dot product of the two diagonals. -/
def diagonalDot (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  (x₂ - x₀) * (x₃ - x₁) + (y₂ - y₀) * (y₃ - y₁)

/-- Difference of squared diagonal lengths. -/
def diagonalNormDiff (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  (x₂ - x₀) ^ 2 + (y₂ - y₀) ^ 2 -
    ((x₃ - x₁) ^ 2 + (y₃ - y₁) ^ 2)

theorem midpointX_cyclic (x₀ x₁ x₂ x₃ : ℝ) :
    midpointX x₁ x₂ x₃ x₀ = -midpointX x₀ x₁ x₂ x₃ := by
  unfold midpointX
  ring

theorem midpointY_cyclic (y₀ y₁ y₂ y₃ : ℝ) :
    midpointY y₁ y₂ y₃ y₀ = -midpointY y₀ y₁ y₂ y₃ := by
  unfold midpointY
  ring

theorem diagonalDot_cyclic (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    diagonalDot x₁ y₁ x₂ y₂ x₃ y₃ x₀ y₀ =
      -diagonalDot x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ := by
  unfold diagonalDot
  ring

theorem diagonalNormDiff_cyclic (x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    diagonalNormDiff x₁ y₁ x₂ y₂ x₃ y₃ x₀ y₀ =
      -diagonalNormDiff x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ := by
  unfold diagonalNormDiff
  ring

/-- Squared-norm identity for the perpendicular diagonal relation. -/
theorem perpendicular_diagonals_equal_norm
    (ax ay bx byCoord : ℝ) (hbx : bx = -ay) (hby : byCoord = ax) :
    ax ^ 2 + ay ^ 2 = bx ^ 2 + byCoord ^ 2 := by
  rw [hbx, hby]
  ring

/-- The perpendicular diagonal relation forces zero dot product. -/
theorem perpendicular_diagonals_zero_dot
    (ax ay bx byCoord : ℝ) (hbx : bx = -ay) (hby : byCoord = ax) :
    ax * bx + ay * byCoord = 0 := by
  rw [hbx, hby]
  ring

/-- Complex diagonal defect factorization, expressed in real coordinates. -/
theorem diagonal_defect_factor_real (ax ay bx byCoord : ℝ) :
    (ax ^ 2 + ay ^ 2 - (bx ^ 2 + byCoord ^ 2)) =
      (ax - byCoord) * (ax + byCoord) + (ay + bx) * (ay - bx) := by
  ring

/-- A quantitative relation between an edge and the next edge's defect. -/
theorem next_edge_defect_x (x₀ x₁ x₂ : ℝ) :
    (x₂ - x₁) - (x₁ - x₀) = x₂ - 2 * x₁ + x₀ := by
  ring

end SquarePeg


namespace SquarePeg

/-- Coordinates relative to P, with U=(u,v) and clockwise quarter-turn
JU=(v,-u). X and Y are the deviations of S and R from the intended square.
The global diagonal defects can be evaluated on these coordinates. -/
def globalLocalResidual (u v x y z w s : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let rx := u+v+x+s*(z-x)
  let ry := v-u+y+s*(w-y)
  let sx := v-u+x
  let sy := -u-v+y
  (z-x,w-y,rx^2+ry^2-(sx^2+sy^2),rx*sx+ry*sy)

theorem global_local_original (u v x y z w : ℝ) :
    globalLocalResidual u v x y z w 1 =
      (midpointX 0 u (u+v+z) (v+x),
       midpointY 0 v (v-u+w) (-u+y),
       diagonalNormDiff 0 0 u v (u+v+z) (v-u+w) (v+x) (-u+y),
       diagonalDot 0 0 u v (u+v+z) (v-u+w) (v+x) (-u+y)) := by
  simp only [globalLocalResidual, midpointX,midpointY,diagonalNormDiff,
    diagonalDot, Prod.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Keeping the midpoint residual fixes the zero set when the second
diagonal evaluation is modified by interpolating Y toward X. -/
theorem global_local_midpoint_reduction (u v x y z w s : ℝ) :
    globalLocalResidual u v x y z w s = (0,0,0,0) ↔
      z=x ∧ w=y ∧ 4*(u*x+v*y)=0 ∧
        2*(v*x-u*y)+(x^2+y^2)=0 := by
  simp only [globalLocalResidual,Prod.mk.injEq]
  constructor
  · rintro ⟨hz,hw,hE,hO⟩
    have hz' : z=x := sub_eq_zero.mp hz
    have hw' : w=y := sub_eq_zero.mp hw
    subst z
    subst w
    refine ⟨rfl,rfl,?_,?_⟩
    · linear_combination hE
    · linear_combination hO
  · rintro ⟨rfl,rfl,hE,hO⟩
    refine ⟨sub_self _,sub_self _,?_,?_⟩
    · linear_combination hE
    · linear_combination hO

/-- On the small-residual neighborhood, removing the quadratic term in
the diagonal dot product cannot create a zero from the opposite orientation. -/
theorem global_local_quadratic_removal (u v x y t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsmall : x^2+y^2 < u^2+v^2)
    (hE : 4*(u*x+v*y)=0)
    (hO : 2*(v*x-u*y)+t*(x^2+y^2)=0) :
    x=0 ∧ y=0 := by
  let N := x^2+y^2
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hdot : u*x+v*y=0 := by linarith only [hE]
  have ho : 2*(v*x-u*y)=-(t*N) := by dsimp [N]; linarith only [hO]
  have hfactor : N*(4*(u^2+v^2)-t^2*N)=0 := by
    calc
      _ = 4*(u*x+v*y)^2+(2*(v*x-u*y))^2-(t*N)^2 := by dsimp [N]; ring
      _ = 0 := by rw [hdot,ho]; ring
  have ht2 : t^2 ≤ 1 := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hm := mul_le_mul_of_nonneg_right ht2 hN
  have hp : 0 < 4*(u^2+v^2)-t^2*N := by
    change N < u^2+v^2 at hsmall
    nlinarith only [hm,hN,hsmall]
  have hz := (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hp)
  change x^2+y^2=0 at hz
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

/-- The second homotopy has precisely the local residual zero set. -/
theorem global_local_linearization_zero (u v x y z w t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsmall : x^2+y^2 < u^2+v^2) :
    (z-x=0 ∧ w-y=0 ∧ 4*(u*x+v*y)=0 ∧
      2*(v*x-u*y)+t*(x^2+y^2)=0) ↔
    x=0 ∧ y=0 ∧ z=0 ∧ w=0 := by
  constructor
  · rintro ⟨hz,hw,hE,hO⟩
    obtain ⟨hx,hy⟩ := global_local_quadratic_removal u v x y t ht ht1 hsmall hE hO
    exact ⟨hx,hy,by linarith only [hz,hx],by linarith only [hw,hy]⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    simp

end SquarePeg
