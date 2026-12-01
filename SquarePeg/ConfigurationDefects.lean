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


namespace SquarePeg

/-- At most one of the circular gaps can exceed half the total length. -/
theorem unique_large_circular_gap (g : Fin 4 → ℝ)
    (hn : ∀ i, 0 ≤ g i) (hs : ∑ i, g i = 1)
    (i j : Fin 4) (hi : 1/2 < g i) (hj : 1/2 < g j) : i=j := by
  classical
  by_contra hij
  have hsub : ({i,j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hn k)
  rw [Finset.sum_insert (by simpa using hij),Finset.sum_singleton,hs] at hle
  linarith

/-- A choice of the omitted large gap is locally constant: each
individual label is selected on an open subset. -/
theorem large_gap_label_open {X : Type*} [TopologicalSpace X]
    (g : X → Fin 4 → ℝ) (i : Fin 4)
    (hc : Continuous (fun x => g x i)) :
    IsOpen {x : X | 1/2 < g x i} :=
  isOpen_lt continuous_const hc

/-- The square section cannot vanish at an adjacent collision unless
all four points coincide. This is the face exclusion needed when
compactifying the shape simplex at a strictly positive span. -/
theorem adjacent_collision_defect_excludes
    (x y a b c d : ℝ)
    (hx : midpointX x x a c=0) (hy : midpointY y y b d=0)
    (ho : diagonalDot x y x y a b c d=0) :
    a=x ∧ b=y ∧ c=x ∧ d=y := by
  have hac : a=c := by unfold midpointX at hx; linarith
  have hbd : b=d := by unfold midpointY at hy; linarith
  subst c
  subst d
  unfold diagonalDot at ho
  have hs : (a-x)^2+(b-y)^2=0 := by nlinarith only [ho]
  have ha : a=x := by
    nlinarith only [hs,sq_nonneg (b-y)]
  have hb : b=y := by
    nlinarith only [hs,sq_nonneg (a-x)]
  exact ⟨ha,hb,ha,hb⟩

/-- Seam flips that arise from changing a globally chosen sign
reference have even parity on a closed chain. -/
theorem canonical_reference_even_flips (s : ℕ → ZMod 2) (n : ℕ)
    (hclosed : s n=s 0) :
    (∑ i ∈ Finset.range n, (s i+s (i+1)))=0 := by
  have htwo : (2 : ZMod 2)=0 := by decide
  have hadd (x : ZMod 2) : x+x=0 := by rw [← two_mul,htwo,zero_mul]
  have htel (k : ℕ) :
      (∑ i ∈ Finset.range k, (s i+s (i+1)))=s 0+s k := by
    induction k with
    | zero => simp [hadd]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      calc
        _ = s 0+s (k+1)+(s k+s k) := by ring
        _ = _ := by rw [hadd,add_zero]
  rw [htel,hclosed,hadd]

end SquarePeg


namespace SquarePeg

/-- Opposite squared radii agree for a parallelogram with equal diagonals,
independently of the chosen polar center. -/
theorem square_radial_balance
    (px py qx qy rx ry sx sy zx zy : ℝ)
    (hx : px+rx=qx+sx) (hy : py+ry=qy+sy)
    (he : (rx-px)^2+(ry-py)^2=(sx-qx)^2+(sy-qy)^2) :
    (px-zx)^2+(py-zy)^2+(rx-zx)^2+(ry-zy)^2 =
      (qx-zx)^2+(qy-zy)^2+(sx-zx)^2+(sy-zy)^2 := by
  have hr : rx=qx+sx-px := by linarith
  have hy' : ry=qy+sy-py := by linarith
  rw [hr,hy'] at he ⊢
  nlinarith only [he]

/-- Four bands with center coefficients 0,1,2,4 cannot balance
under any opposite-pair partition. -/
theorem separated_radial_bands_no_balance (a b c d e : ℝ)
    (he : 0 < e)
    (ha : |a-1| ≤ e/16)
    (hb : |b-(1+e)| ≤ e/16)
    (hc : |c-(1+2*e)| ≤ e/16)
    (hd : |d-(1+4*e)| ≤ e/16) :
    a+b ≠ c+d ∧ a+c ≠ b+d ∧ a+d ≠ b+c := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  refine ⟨?_,?_,?_⟩ <;> intro h <;> linarith

/-- A boundary face sign survives an additive error smaller than the
half-width of the parameter box. -/
theorem transfer_box_face_sign (h x err : ℝ)
    (hh : 0 < h) (he : |err| < h) :
    (x=h → 0 < x+err) ∧ (x= -h → x+err<0) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  constructor <;> intro hx <;> linarith

/-- In a linear square detector, the transverse-error contribution
to each coordinate is bounded by four pointwise error budgets.
The two components of the quarter-turn of the side error are
already included in these scalar inequalities. -/
theorem transfer_residual_coordinate_bound (a b c d e : ℝ)
    (ha : |a| ≤ e) (hb : |b| ≤ e)
    (hc : |c| ≤ e) (hd : |d| ≤ e) :
    |a-b-c+d| ≤ 4*e := by
  have h1 := abs_sub a b
  have h2 := abs_sub (a-b) c
  have h3 := abs_add (a-b-c) d
  linarith only [ha,hb,hc,hd,h1,h2,h3]

end SquarePeg


namespace SquarePeg

/-- Example transverse model: the first three model directions are
horizontal, the fourth is vertical.  The inverse has row-sum norm 3. -/
theorem transfer_example_inverse (p q r s : ℝ) :
    let a := -p
    let b := s-q+p
    let c := r-q
    let d := p-q
    (-a,-a-d,c-a-d,b-d)=(p,q,r,s) := by
  dsimp
  congr 1 <;> ring_nf

theorem transfer_example_inverse_bound (a b c d e : ℝ)
    (ha : |a| ≤ e) (hb : |b| ≤ e)
    (hc : |c| ≤ e) (hd : |d| ≤ e) :
    |-a| ≤ 3*e ∧ |-a-d| ≤ 3*e ∧
      |c-a-d| ≤ 3*e ∧ |b-d| ≤ 3*e := by
  have he : 0 ≤ e := (abs_nonneg a).trans ha
  rw [abs_neg]
  have h1 : |-a-d| ≤ |a|+|d| := by
    simpa only [abs_neg] using abs_sub (-a) d
  have h2 := abs_sub c a
  have h3 := abs_sub (c-a) d
  have h4 := abs_sub b d
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [he,ha,hb,hc,hd,h1,h2,h3,h4]

end SquarePeg


namespace SquarePeg

/-- The determinant of the complex opposite-vertex products factors
as the product of the center-diagonal dot and cross products. -/
theorem spiral_opposite_product_factor (x y a b : ℝ) :
    ((x^2-y^2)-(a^2-b^2))*(2*x*y+2*a*b) -
    (2*x*y-2*a*b)*((x^2-y^2)+(a^2-b^2)) =
    4*(x*a+y*b)*(x*b-y*a) := by
  ring

/-- If the opposite-vertex products have the same phase, at least
one pair of opposite vertices has equal squared radii. -/
theorem spiral_equal_phase_equal_radius (x y a b : ℝ)
    (hphase : ((x^2-y^2)-(a^2-b^2))*(2*x*y+2*a*b) -
      (2*x*y-2*a*b)*((x^2-y^2)+(a^2-b^2))=0) :
    (x+a)^2+(y+b)^2=(x-a)^2+(y-b)^2 ∨
    (x-b)^2+(y+a)^2=(x+b)^2+(y-a)^2 := by
  rw [spiral_opposite_product_factor] at hphase
  have hz : (x*a+y*b)*(x*b-y*a)=0 := by linarith only [hphase]
  rcases mul_eq_zero.mp hz with h | h
  · left
    nlinarith only [h]
  · right
    nlinarith only [h]

/-- Strict radial injectivity of both opposite vertex pairs
contradicts the phase constraint. -/
theorem spiral_phase_obstruction (x y a b : ℝ)
    (hphase : ((x^2-y^2)-(a^2-b^2))*(2*x*y+2*a*b) -
      (2*x*y-2*a*b)*((x^2-y^2)+(a^2-b^2))=0)
    (h1 : (x+a)^2+(y+b)^2 ≠ (x-a)^2+(y-b)^2)
    (h2 : (x-b)^2+(y+a)^2 ≠ (x+b)^2+(y-a)^2) : False := by
  rcases spiral_equal_phase_equal_radius x y a b hphase with h | h
  · exact h1 h
  · exact h2 h

/-- The affine squared-radius relation turns opposite radial balance
into exact equality of the corresponding unwrapped angle sums. -/
theorem affine_radius_angle_balance (a b p q r s : ℝ)
    (hb : b ≠ 0)
    (h : (a+b*p)+(a+b*r)=(a+b*q)+(a+b*s)) :
    p+r=q+s := by
  have hz : b*(p+r-q-s)=0 := by linarith only [h]
  rcases mul_eq_zero.mp hz with hh | hh
  · exact (hb hh).elim
  · linarith only [hh]

/-- The winding area of a linear squared-radius profile from
1/N to 4/N over N turns is independent of N. -/
theorem affine_spiral_fixed_area (N : ℝ) (hN : 0 < N) :
    (2*Real.pi*N)/4*(1/N+4/N)=5*Real.pi/2 := by
  field_simp [ne_of_gt hN]
  <;> ring

end SquarePeg


namespace SquarePeg

/-- The two endpoint sample values are recovered from their fixed
half-difference and their mean-offset. -/
theorem spiral_fixed_difference_samples (x y z a h : ℝ)
    (ha : (x-y)/2=a) (hh : (x+y)/2-z=h) :
    x=z+h+a ∧ y=z+h-a := by
  constructor <;> linarith only [ha,hh]

/-- Exact midpoint translation equation: subtracting an affine or
exponential solution's two endpoint values gives the same
translation multiplier. This scalar identity is used for the
exceptional inverse profiles. -/
theorem spiral_midpoint_affine (A B m a : ℝ) :
    ((A*(m-a)+B)+(A*(m+a)+B))/2=A*m+B := by ring

theorem spiral_midpoint_exponential (A B x u v w : ℝ)
    (hw : w=(u+v)/2) :
    ((A*x*u+B)+(A*x*v+B))/2=A*x*w+B := by
  rw [hw]
  ring

/-- The robust third-coordinate face signs for a finite-difference
degree box, even if the interior is not monotone. -/
theorem spiral_finite_difference_face_sign (lo hi target err margin : ℝ)
    (hm : 0 < margin) (hl : lo ≤ target-margin)
    (hh : target+margin ≤ hi) (he : |err| < margin) :
    lo+err-target<0 ∧ 0<hi+err-target := by
  obtain ⟨he1,he2⟩ := abs_lt.mp he
  constructor <;> linarith only [hl,hh,he1,he2]

end SquarePeg


namespace SquarePeg

/-- A relative angular error on a bounded normalized radial window
becomes a uniform absolute error after normalization. -/
theorem radial_crossing_relative_error (a f A eta : ℝ)
    (hA : 0 < A) (heta : 0 ≤ eta)
    (hf : 0 ≤ f) (hbound : f ≤ 2*A)
    (he : |a-f| ≤ eta*f) :
    |(a-f)/A| ≤ 2*eta := by
  rw [abs_div, abs_of_pos hA]
  apply (div_le_iff₀ hA).2
  calc
    |a-f| ≤ eta*f := he
    _ ≤ eta*(2*A) := mul_le_mul_of_nonneg_left hbound heta
    _ = 2*eta*A := by ring

/-- A pairwise angular difference costs at most twice the individual
angular error; the harmonic change of variables costs no more. -/
theorem radial_crossing_harmonic_error (a b c d E : ℝ)
    (ha : |a| ≤ E) (hb : |b| ≤ E)
    (hc : |c| ≤ E) (hd : |d| ≤ E) :
    |(c-a)/2| ≤ E ∧ |(d-b)/2| ≤ E ∧
    |(a-b+c-d)/2| ≤ 2*E := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,
    abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

/-- Radial constraints have strict opposite face signs for any
interior target, regardless of backtracking in between. -/
theorem radial_crossing_endpoint_signs (lo hi target margin : ℝ)
    (hm : 0 < margin) (hl : lo+margin ≤ target)
    (hh : target+margin ≤ hi) :
    lo-target < 0 ∧ 0 < hi-target := by
  constructor <;> linarith

end SquarePeg


namespace SquarePeg

/-- At the centered modulated square, the two symmetric and
antisymmetric blocks of the leading angular Jacobian are invertible.
This explicit kernel computation avoids a matrix API dependency. -/
theorem modulated_spiral_jacobian_injective (t u v phi : ℝ)
    (h0 : -4*t-4*u+v/2+phi=0)
    (h1 : -2*t-u/2-2*v+phi=0)
    (h2 : -4*t+4*u-v/2+phi=0)
    (h3 : -2*t+u/2+2*v+phi=0) :
    t=0 ∧ u=0 ∧ v=0 ∧ phi=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h0,h1,h2,h3]

/-- The positive periodic modulation stays uniformly separated
from zero using only the elementary sine and cosine bounds. -/
theorem modulated_spiral_amplitude_bounds (c s : ℝ)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    7/4 ≤ 3+c+s/4 ∧ 3+c+s/4 ≤ 17/4 := by
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  obtain ⟨hs1,hs2⟩ := abs_le.mp hs
  constructor <;> linarith

/-- Strictly different positive angular parameters on the same ray
have distinct squared radii when their amplitude agrees. -/
theorem modulated_spiral_ray_order (a x y : ℝ)
    (ha : 0 < a) (hx : 0 < x) (hxy : x < y) :
    a/y < a/x := by
  have hy : 0 < y := lt_trans hx hxy
  apply (div_lt_div_iff₀ hy hx).2
  exact mul_lt_mul_of_pos_left hxy ha

end SquarePeg


namespace SquarePeg

/-- Equal opposite squared radii in a square are exactly the
vanishing of one of the two center projections. -/
theorem paired_coil_opposite_radius (x y u v : ℝ)
    (h : (x*u+y*v)*(y*u-x*v)=0) :
    (x+u)^2+(y+v)^2=(x-u)^2+(y-v)^2 ∨
    (x-v)^2+(y+u)^2=(x+v)^2+(y-u)^2 := by
  rcases mul_eq_zero.mp h with h1 | h2
  · left
    nlinarith only [h1]
  · right
    nlinarith only [h2]

/-- An antipodal opposite pair in a square forces its center
to coincide with the polar origin. -/
theorem paired_coil_antipodal_center (x y u v : ℝ)
    (hx : x+u= -(x-u)) (hy : y+v= -(y-v)) :
    x=0 ∧ y=0 := by
  constructor <;> linarith only [hx,hy]

/-- The cubic coefficient placing the constructed vertex inside
the radial connector is positive. This identity is after the
implicit solution's lower-order cancellation. -/
theorem paired_coil_connector_cubic (a : ℝ) (ha : 0<a) :
    a^2-a^3/2+a*((a^2-a)/2)=a^2/2 ∧
    0<a^2/2 := by
  constructor
  · ring
  · positivity

theorem paired_coil_connector_vertical_coefficient (a : ℝ)
    (ha : 1<a) : 0<(a^2-a)/2 := by
  have h := mul_pos (show 0<a by linarith) (show 0<a-1 by linarith)
  nlinarith only [h]

end SquarePeg


namespace SquarePeg

/-- Subtract the two conformal primitive decompositions and
the common-sector Green identity. The remaining conjugate
increment is determined by the two area terms and boundary area. -/
theorem welding_common_gate_identity
    (Ai Ao Ki Ko Mi Mo S : ℝ)
    (hi : Ai = Ki/4 + Mi) (ho : Ao = Ko/4 + Mo)
    (h : Ai-Ao = -S) :
    Ki-Ko = 4*(Mo-Mi-S) := by
  linarith only [hi,ho,h]

/-- A continuous correction cannot generate a nonvanishing
oscillation in one primitive if the other oscillation is small. -/
theorem welding_commutator_oscillation
    (u v U V b B eps eta : ℝ)
    (h1 : u-U=b) (h2 : v-V=B)
    (h : |v-u| ≤ eps) (hb : |B-b| ≤ eta) :
    |V-U| ≤ eps+eta := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [h1,h2,hl,bu],
    by linarith only [h1,h2,hu,bl]⟩

/-- A conjugate increment bounded below by c transfers to the
other side with the same sign whenever the correction is small. -/
theorem welding_commutator_positive_transfer
    (u v U V b B c : ℝ)
    (hc : 0 < c) (h1 : u-U=b) (h2 : v-V=B)
    (h : c ≤ v-u) (hb : |B-b| ≤ c/2) :
    c/2 ≤ V-U := by
  linarith only [h1,h2,h,(abs_le.mp hb).2]

/-- The analogous negative increment transfer. -/
theorem welding_commutator_negative_transfer
    (u v U V b B c : ℝ)
    (hc : 0 < c) (h1 : u-U=b) (h2 : v-V=B)
    (h : v-u ≤ -c) (hb : |B-b| ≤ c/2) :
    V-U ≤ -(c/2) := by
  linarith only [h1,h2,h,(abs_le.mp hb).1]

end SquarePeg


namespace SquarePeg

/-- Labels of spanning arcs of the Jordan sector. The first
and second labels refer to original boundary flanks, while the
third includes artificial connectors and seam-straddling arcs. -/
inductive WindingSectorPiece where
  | firstFlank
  | secondFlank
  | exceptional
  deriving DecidableEq

def windingSectorFirst : WindingSectorPiece → ℕ
  | .firstFlank => 1
  | _ => 0

def windingSectorExceptional : WindingSectorPiece → ℕ
  | .exceptional => 1
  | _ => 0

/-- A good pair has positive oriented crossing on the first
flank and negative oriented crossing on the second flank. -/
def windingSectorGoodPair : WindingSectorPiece → WindingSectorPiece → ℕ
  | .firstFlank, .secondFlank => 1
  | _, _ => 0

/-- Charge a positive first-flank excess to a mixed pair or
to an exceptional arc. Here a and b are the positive and
negative members of an adjacent alternating pair. -/
theorem winding_sector_pair_charge (a b : WindingSectorPiece) :
    windingSectorFirst a ≤ windingSectorFirst b +
      windingSectorGoodPair a b +
      (windingSectorExceptional a + windingSectorExceptional b) := by
  cases a <;> cases b <;> decide

/-- Sum the charge over arbitrarily many adjacent pairs. -/
theorem winding_sector_total_pair_charge
    (a b : ℕ → WindingSectorPiece) (n : ℕ) :
    (Finset.range n).sum (fun i => windingSectorFirst (a i)) ≤
      (Finset.range n).sum (fun i => windingSectorFirst (b i)) +
      (Finset.range n).sum (fun i => windingSectorGoodPair (a i) (b i)) +
      (Finset.range n).sum (fun i =>
        windingSectorExceptional (a i) + windingSectorExceptional (b i)) := by
  classical
  have h :
      (Finset.range n).sum (fun i => windingSectorFirst (a i)) ≤
        (Finset.range n).sum (fun i => windingSectorFirst (b i) +
          windingSectorGoodPair (a i) (b i) +
          (windingSectorExceptional (a i) + windingSectorExceptional (b i))) :=
    Finset.sum_le_sum (fun i _ => winding_sector_pair_charge (a i) (b i))
  simpa only [Finset.sum_add_distrib] using h

/-- The signed first-flank excess forces many genuinely mixed
pairs even when some crossings are from artificial connectors. -/
theorem winding_sector_mixed_count (W S G X V beta eps : ℝ)
    (hb : 0 < beta) (hW : 0 ≤ W)
    (hs : W-6 ≤ S) (hcharge : S ≤ G+X)
    (hx : X ≤ V/beta+4) (hv : V ≤ eps*W) :
    W-10-eps*W/beta ≤ G := by
  have h := div_le_div_of_nonneg_right hv (le_of_lt hb)
  linarith only [hs,hcharge,hx,h]

/-- Short artificial end crosscuts carry a negligible angular
variation budget relative to the common winding at a chosen
center; the mixed-pair lower bound then retains half the winding. -/
theorem winding_sector_half_count (W G ratio : ℝ)
    (hW : 40 ≤ W) (hr : ratio ≤ W/4)
    (h : W-10-ratio ≤ G) :
    W/2 ≤ G := by linarith only [hW,hr,h]

end SquarePeg


namespace SquarePeg

/-- The alternating squared-radius identity for an anchored
Euclidean square. It holds at every center and orientation. -/
theorem connector_phase_squared_radius_cancel (x y u v : ℝ) :
    ((x+u)^2+(y+v)^2)+((x-v)^2+(y+u)^2) -
      ((x+u-v)^2+(y+u+v)^2)-(x^2+y^2)=0 := by ring

/-- Two adjacent phase contacts and the opposite combination
on one lattice force the fourth nonanchor phase onto it. -/
theorem connector_phase_lattice_closure
    (b h q s o C : ℝ) (i j k : ℤ)
    (hq : q=b+(i:ℝ)*h) (hs : s=b+(j:ℝ)*h)
    (hC : C=b+(k:ℝ)*h) (ho : C=q+s-o) :
    o=b+((i+j-k:ℤ):ℝ)*h := by
  push_cast
  linarith only [hq,hs,hC,ho]

/-- The lower and upper face margins may be tested using
only the defect values at the two adjacent-contact solutions. -/
theorem connector_phase_endpoint_signs
    (a₀ a₁ h k D₀ D₁ C₀ C₁ target : ℝ)
    (ha : a₁=a₀+h) (ht : target=a₀+(k+1)*h)
    (hc₀ : C₀=a₀+D₀) (hc₁ : C₁=a₁+D₁)
    (hl : D₀<(k+1)*h) (hu : k*h<D₁) :
    C₀-target<0 ∧ 0<C₁-target := by
  constructor <;> nlinarith only [ha,ht,hc₀,hc₁,hl,hu]

/-- A shared open lattice cell at the two endpoints forces
a defect drop of more than the anchor sweep minus one cell. -/
theorem connector_phase_cell_drop
    (a₀ a₁ h m C₀ C₁ l D₀ D₁ : ℝ)
    (ha : a₁=a₀+m*h)
    (hc₀ : C₀=a₀+D₀) (hc₁ : C₁=a₁+D₁)
    (hl : l<C₀) (hu : C₁<l+h) :
    (m-1)*h < D₀-D₁ := by
  nlinarith only [ha,hc₀,hc₁,hl,hu]

/-- With uniformly bounded endpoint defects in mesh units,
a square-free connector cannot sweep arbitrarily many cells. -/
theorem connector_phase_sweep_budget
    (h m D₀ D₁ B : ℝ) (hh : 0 < h)
    (hd : (m-1)*h<D₀-D₁)
    (h₀ : |D₀|≤B*h) (h₁ : |D₁|≤B*h) :
    m<2*B+1 := by
  have hu := (abs_le.mp h₀).2
  have hl := (abs_le.mp h₁).1
  have hmul : m*h < (2*B+1)*h := by
    nlinarith only [hd,hu,hl]
  exact (mul_lt_mul_right hh).mp hmul

end SquarePeg
