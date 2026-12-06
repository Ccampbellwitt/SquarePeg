import SquarePeg.WindingCrosscutBarriers

namespace SquarePeg

/-! Scalar support for square-completion, configuration pairing, and chord-pocket
bounds. No topological degree, Poisson kernel, or Liouville theorem is formalized here. -/

theorem completion_radial_packing (e mu M : ℝ)
    (hmu : 0 < mu) (h : mu*(M-1) ≤ e) :
    M ≤ 1+e/mu := by
  have h' : M-1 ≤ e/mu := (le_div_iff₀ hmu).2 (by linarith)
  linarith

theorem completion_escape_count (M K E : ℝ)
    (hK : 0 < K) (h : M ≤ (E+1)*K) :
    M/K-1 ≤ E := by
  have h' := (div_le_iff₀ hK).2 h
  linarith

theorem completion_clearance_margin (K w eps L : ℝ)
    (hK : 0 < K+1) (h : L ≤ K*w+(K+1)*eps) :
    (L-K*w)/(K+1) ≤ eps := by
  apply (div_le_iff₀ hK).2
  linarith

theorem completion_half_margin (K w eps L : ℝ)
    (hK : 0 < K+1) (hw : K*w ≤ L/2)
    (h : L ≤ K*w+(K+1)*eps) :
    L/(2*(K+1)) ≤ eps := by
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hK)).2
  nlinarith only [h,hw]

theorem completion_box_exists (K w eps L : ℝ)
    (hK : 0 < K) (h : K*w+(K+1)*eps < L) :
    ∃ delta : ℝ, w+eps < delta ∧ K*delta+eps < L := by
  have hb : w+eps < (L-eps)/K := by
    apply (lt_div_iff₀ hK).2
    linarith
  refine ⟨(w+eps+(L-eps)/K)/2, by linarith, ?_⟩
  have hh : (w+eps+(L-eps)/K)/2 < (L-eps)/K := by linarith
  have hm := (lt_div_iff₀ hK).1 hh
  linarith

theorem completion_singular_value_bound (sigma K w eps L c : ℝ)
    (hs : 0 < sigma) (hL : eps < L) (hw : 0 ≤ w+eps)
    (hK : K*sigma ≤ c) (h : L-eps ≤ K*(w+eps)) :
    sigma ≤ c*(w+eps)/(L-eps) := by
  apply (le_div_iff₀ (sub_pos.mpr hL)).2
  have h₁ := mul_le_mul_of_nonneg_right h (le_of_lt hs)
  have h₂ := mul_le_mul_of_nonneg_right hK hw
  nlinarith only [h₁,h₂]

theorem completion_curvature_integral_bound (g eps c t : ℝ)
    (hg : g ≤ eps-c*t^2/2) (h : eps < c*t^2/2) :
    g < 0 := by linarith

theorem completion_velocity_inverse (c v w z : ℝ)
    (h₁ : w=c+v) (h₂ : z=c-v) :
    c=(w+z)/2 ∧ v=(w-z)/2 := by
  constructor <;> linarith

theorem completion_area_bilinear_cancel
    (cx cy vx vy dcx dcy dvx dvy : ℝ) :
    (cx+vx)*(dcy+dvy)-(cy+vy)*(dcx+dvx)
    -((cx-vy)*(dcy+dvx)-(cy+vx)*(dcx-dvy))
    +((cx-vx)*(dcy-dvy)-(cy-vy)*(dcx-dvx))
    -((cx+vy)*(dcy-dvx)-(cy-vx)*(dcx+dvy))=0 := by ring

theorem completion_area_integer_obstruction (A : ℝ) (k : ℤ)
    (hA : 0 < A) :
    ¬ (0 < |(k:ℝ)*A| ∧ |(k:ℝ)*A| < A) := by
  intro h
  rw [abs_mul,abs_of_pos hA] at h
  have hkn : k ≠ 0 := by
    intro hk
    subst k
    norm_num at h
  have hk : (1:ℤ) ≤ |k| := by
    have hpos : 0 < |k| := abs_pos.mpr hkn
    omega
  have hkr : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast hk
  have hm := mul_le_mul_of_nonneg_right hkr (le_of_lt hA)
  linarith [h.2]

theorem completion_defect_inverse (ax ay bx by_ : ℝ) :
    let cx := bx-(ay-by_)
    let cy := by_+ax-bx
    let dx := ax-(ay-by_)
    let dy := ay+ax-bx
    dx-bx=(ax-bx)-(ay-by_) ∧ dy-by_=(ay-by_)+(ax-bx)
      ∧ cx=dx+bx-ax ∧ cy=dy+by_-ay := by
  dsimp
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem completion_relabel (ax ay bx by_ : ℝ) :
    let cx := bx-ay+by_
    let cy := by_+ax-bx
    let dx := ax-ay+by_
    let dy := ay+ax-bx
    cx-(by_-cy)=dx ∧ cy+(bx-cx)=dy ∧
      bx-(by_-cy)=ax ∧ by_+(bx-cx)=ay := by
  dsimp
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem completion_fixed_q_inverse (ax ay qx qy : ℝ) :
    let bx := ax+ay-qy
    let by_ := ay-ax+qx
    let cx := qx+ay-qy
    let cy := qy-ax+qx
    ax-ay+by_=qx ∧ ay+ax-bx=qy ∧
    bx-ay+by_=cx ∧ by_+ax-bx=cy := by
  dsimp
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem completion_equal_jacobians (ux uy vx vy : ℝ) :
    (-uy)*(vy-vx)-ux*(vx+vy) =
      (ux-uy)*(-vx)-(uy+ux)*vy := by ring

theorem completion_collapsed_degree_det (vx vy : ℝ) :
    vy*vy-(-vx)*vx=vx^2+vy^2 := by ring

theorem completion_parity_pair (d : ℕ) : (d+d)%2=0 := by omega

theorem completion_endpoint_type_parity (a b c : ℕ)
    (ha : a%2=1) (hc : c%2=1) (h : (a+b+c)%2=0) :
    b%2=0 := by omega

theorem completion_order_scale (s d : ℝ)
    (h : d ≤ Real.sqrt 2*s) :
    d/Real.sqrt 2 ≤ s := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))).2
  linarith

theorem completion_winding_sum (a b c : ℤ)
    (h : a+b+c=1) : 1≤a ∨ 1≤b ∨ 1≤c := by omega

theorem completion_angular_overshoot (pi n alpha : ℝ)
    (hp : 0 ≤ pi) (hn : 1 ≤ n) (ha : -(pi/2) ≤ alpha) :
    3*pi/2 ≤ 2*pi*n+alpha := by
  have hm := mul_le_mul_of_nonneg_left hn (show 0≤2*pi by linarith)
  linarith

theorem completion_chord_packing (N delta ell : ℝ)
    (hN : 0<N) (h : N*delta ≤ ell) :
    delta ≤ ell/N := by
  apply (le_div_iff₀ hN).2
  nlinarith only [h]

theorem completion_pocket_disk (eps s : ℝ)
    (h : 0≤eps) (hs : eps≤s) :
    eps^2/2 ≤ s^2 := by
  have hm := mul_nonneg (sub_nonneg.mpr hs) (show 0≤s+eps by linarith)
  nlinarith [sq_nonneg eps]

theorem completion_disjoint_budget (count clearance area circleConst : ℝ)
    (hclear : 0 < clearance) (hpc : 0 < circleConst)
    (h : count * (circleConst * clearance^2 / 2) ≤ area) :
    count ≤ 2 * area / (circleConst * clearance^2) := by
  have hd : 0 < circleConst * clearance^2 := mul_pos hpc (pow_pos hclear 2)
  apply (le_div_iff₀ hd).2
  nlinarith only [h]


theorem pocket_quadratic_area (C l d area pi : ℝ)
    (hp : 0≤pi) (hd : d^2 ≤ C*l) (ha : area≤pi*d^2) :
    area≤pi*C*l := by
  have hm := mul_le_mul_of_nonneg_left hd hp
  nlinarith only [ha,hm]

theorem pocket_finite_sum_budget (n : ℕ) (l area : Fin n → ℝ)
    (C L : ℝ) (hC : 0≤C)
    (h : ∀ j, area j ≤ C*l j)
    (hl : ∑ j, l j ≤ L) :
    ∑ j, area j ≤ C*L := by
  calc
    ∑ j, area j ≤ ∑ j, C*l j := Finset.sum_le_sum (fun j _ => h j)
    _ = C*(∑ j, l j) := by rw [Finset.mul_sum]
    _ ≤ C*L := mul_le_mul_of_nonneg_left hl hC

theorem pocket_winding_integral_budget (windArea innerArea outerArea C L : ℝ)
    (hW : windArea ≤ innerArea + outerArea) (hi : innerArea + outerArea ≤ C * L) :
    windArea ≤ C * L := by linarith


theorem pocket_bottleneck_ratio (c r l : ℝ)
    (hc : 0<c) (h : c*r^2≤l) :
    r^2≤l/c := by
  apply (le_div_iff₀ hc).2
  nlinarith only [h]

end SquarePeg
