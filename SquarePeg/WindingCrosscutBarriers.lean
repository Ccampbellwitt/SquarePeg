import SquarePeg.CompletedMonotoneAction

namespace SquarePeg

/-! Exact algebra for the winding and mixed-crosscut research.
The winding-number, measure, conformal and degree arguments remain paper-level. -/

theorem winding_packing_span (r₁ r₂ r₃ ell : ℝ)
    (h₁ : ell ≤ 2*r₃) (h₂ : r₁ ≤ r₃+3*ell/2) :
    r₁ ≤ 4*r₃ := by linarith

theorem winding_cone_product (x₁ x₂ y₁ y₂ : ℝ)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hy₁ : |y₁| ≤ x₁/2) (hy₂ : |y₂| ≤ x₂/2) :
    0 < x₁*x₂+y₁*y₂ := by
  have hmul := mul_le_mul hy₁ hy₂ (abs_nonneg y₂) (by linarith : 0 ≤ x₁/2)
  have hab : |y₁*y₂| ≤ x₁/2*(x₂/2) := by
    rw [abs_mul]
    exact hmul
  have hp : 0 < x₁*x₂ := mul_pos hx₁ hx₂
  nlinarith only [(abs_le.mp hab).1,hp]

theorem winding_closed_chord_bound (r s l : ℝ)
    (h : s*l ≤ r-s) :
    s*l/10 ≤ (r-s)/10 := by linarith

theorem winding_packing_count (m delta r : ℝ)
    (hd : 0 < delta) (hspan : (m-1)*delta ≤ r/2) :
    m ≤ 1+r/(2*delta) := by
  have hden : 0 < 2*delta := by linarith
  have hh : m-1 ≤ r/(2*delta) := by
    apply (le_div_iff₀ hden).2
    nlinarith only [hspan]
  linarith

theorem winding_exponent_threshold (d p : ℝ) (hd : d<2)
    (hp : d+p<3) : 0<2-d ∧ 0<3-d-p := by
  constructor <;> linarith

theorem mixed_crosscut_inverse (R p₁ p₂ p₃ p₄ : ℝ) :
    let x := (p₁+p₃)/2
    let a := R+(p₁-p₃)/2
    let y := p₂-(p₁-p₃)/2
    let b := p₄-(p₁+p₃)/2
    x+a-R=p₁ ∧ y+a-R=p₂ ∧ x-a+R=p₃ ∧ x+b=p₄ := by
  dsimp
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem mixed_crosscut_remaining (R p₁ p₂ p₃ p₄ : ℝ) :
    let x := (p₁+p₃)/2
    let a := R+(p₁-p₃)/2
    let y := p₂-(p₁-p₃)/2
    let b := p₄-(p₁+p₃)/2
    y+b=p₂+p₄-p₁ ∧ x-b=p₁+p₃-p₄ ∧
    y-b=p₂+p₃-p₄ ∧ y-a+R=p₂+p₃-p₁ := by
  dsimp
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem mixed_crosscut_three_margin (p q s delta : ℝ)
    (hp : |p| ≤ delta) (hq : |q| ≤ delta) (hs : |s| ≤ delta) :
    |p+q-s| ≤ 3*delta := by
  obtain ⟨pl,pu⟩ := abs_le.mp hp
  obtain ⟨ql,qu⟩ := abs_le.mp hq
  obtain ⟨sl,su⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mixed_crosscut_noncollapse (R delta p q : ℝ)
    (hR : delta < R) (hp : |p| ≤ delta) (hq : |q| ≤ delta) :
    0 < R+(p-q)/2 := by
  linarith [(abs_le.mp hp).1,(abs_le.mp hq).2]

theorem mixed_crosscut_unequal_height (x y a R₁ R₂ R₃ : ℝ)
    (h₁ : x+a=R₁) (h₂ : y+a=R₂) (h₃ : x-a= -R₃) :
    a-y=R₁+R₃-R₂ := by linarith

theorem rotating_crosscut_inward_margin (R e : ℝ)
    (he : 0<e) (hR : 100*e ≤ R) :
    (R-2*e)^2+16*e^2 < (R-e)^2 := by
  have hp := mul_pos he (show 0 < 2*R-19*e by linarith)
  nlinarith only [hp]

theorem rotating_crosscut_outward_margin (R e : ℝ) (he : 0<e) :
    R+e<R+2*e := by linarith

theorem rotating_crosscut_radial_faces (R e p q s : ℝ)
    (he : 0<e) (hp : |p| ≤ 2*e) (hq : |q| ≤ 2*e)
    (hs : |s| ≤ 2*e) :
    (R-8*e)-R+p+q-s<0 ∧ 0<(R+8*e)-R+p+q-s := by
  obtain ⟨pl,pu⟩ := abs_le.mp hp
  obtain ⟨ql,qu⟩ := abs_le.mp hq
  obtain ⟨sl,su⟩ := abs_le.mp hs
  constructor <;> linarith

theorem rotating_crosscut_barrier_radius (r Rlo Rhi e gap : ℝ)
    (hlo : r-Rlo ≤ 8*e+gap) (hhi : Rhi-r ≤ 8*e+gap) :
    r-(16*e+gap) ≤ Rlo-8*e ∧ Rhi+8*e ≤ r+(16*e+gap) := by
  constructor <;> linarith

theorem rotating_crosscut_lift_padding (S T P pad : ℝ)
    (h : T+P+2*pad ≤ S) :
    P ≤ S-(T+2*pad) := by linarith

theorem dual_crosscut_inverse (p₁ p₂ p₃ Y : ℝ) :
    let y := (p₁+p₃)/2
    let b := (p₁-p₃)/2
    let x := p₂+b
    let a := y-Y
    x+a=p₁+p₂-Y ∧ y+b=p₁ ∧ x-b=p₂ ∧
    y+a=p₁+p₃-Y ∧ x-a=Y+p₂-p₃ ∧ y-b=p₃ ∧
    x+b=p₁+p₂-p₃ ∧ y-a=Y := by
  dsimp
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem dual_crosscut_longitudinal (R Y p q delta L : ℝ)
    (hY : |Y+R| < L-2*delta) (hp : |p| ≤ delta) (hq : |q| ≤ delta) :
    |p+q-Y-R|<L ∧ |Y+p-q+R|<L := by
  obtain ⟨yl,yu⟩ := abs_lt.mp hY
  obtain ⟨pl,pu⟩ := abs_le.mp hp
  obtain ⟨ql,qu⟩ := abs_le.mp hq
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem dual_crosscut_target_faces (delta p q s : ℝ)
    (hd : 0<delta) (hp : |p| ≤ delta) (hq : |q| ≤ delta)
    (hs : |s| ≤ delta) :
    0<p+q-s+4*delta ∧ p+q-s-4*delta<0 := by
  obtain ⟨pl,pu⟩ := abs_le.mp hp
  obtain ⟨ql,qu⟩ := abs_le.mp hq
  obtain ⟨sl,su⟩ := abs_le.mp hs
  constructor <;> linarith

theorem dual_crosscut_noncollapse (R L Y delta p q : ℝ)
    (hR : L<R) (hd : 0<delta)
    (hY : |Y+R| < L-2*delta) (hp : |p| ≤ delta) (hq : |q| ≤ delta) :
    R-L+delta < (p+q)/2-Y := by
  linarith [(abs_lt.mp hY).2,(abs_le.mp hp).1,(abs_le.mp hq).1]

theorem square_quarter_turn_identity (a b : ℝ) :
    (-a-b)^2+(a-b)^2=2*(a^2+b^2) ∧
    (-a-b)*(b-a)+(a-b)*(-a-b)=0 := by
  constructor <;> ring

theorem radial_zigzag_low (R e y : ℝ) (he : 0<e)
    (hR : 100*e ≤ R) (hy : 9*R/10 ≤ y) :
    R^2-4*e*y+4*e^2 < (R-e)^2 := by
  have hp := mul_pos he (show 0 < 4*y-2*R-3*e by linarith)
  nlinarith only [hp]

theorem radial_zigzag_high (R e y : ℝ) (he : 0<e)
    (hR : 100*e ≤ R) (hy : 9*R/10 ≤ y) :
    (R+e)^2 < R^2+4*e*y+4*e^2 := by
  have hp := mul_pos he (show 0 < 4*y-2*R+3*e by linarith)
  nlinarith only [hp]

theorem radial_zigzag_lipschitz (dx a b : ℝ) (ha : |a|≤dx/4)
    (hb : |b|≤dx/4) : |a+b|≤dx/2 := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem action_positive_level_not_diagonal (Q lambda : ℝ)
    (hQ : Q=0) (hl : 0<lambda) : Q≠lambda := by linarith

theorem action_tail_level_exists (wL wR : ℝ)
    (hr : 0≤wR) (h : wR<wL) :
    wR^2/2 < (wR^2+wL^2)/4 ∧ (wR^2+wL^2)/4 < wL^2/2 := by
  have hp := mul_pos (sub_pos.mpr h) (show 0<wL+wR by linarith)
  constructor <;> nlinarith only [hp]

end SquarePeg
