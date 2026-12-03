import SquarePeg.FilteredBarcode

namespace SquarePeg

/-! Elementary algebra underlying oriented rhombus parity and the
two-diagonal winding detector. The geometric configuration-space
construction and connectedness argument remain in the research note. -/

def orientedDet (u v : ℝ × ℝ) : ℝ :=
  u.1*v.2-u.2*v.1

def orientedNormSq (u : ℝ × ℝ) : ℝ :=
  u.1^2+u.2^2

def orientedDot (u v : ℝ × ℝ) : ℝ :=
  u.1*v.1+u.2*v.2

theorem oriented_rotation_det (u v : ℝ × ℝ) :
    orientedDet v (-u.1,-u.2)=orientedDet u v := by
  unfold orientedDet
  dsimp
  ring

theorem oriented_rotation_imbalance (u v : ℝ × ℝ) :
    orientedNormSq v-orientedNormSq (-u.1,-u.2)
      = -(orientedNormSq u-orientedNormSq v) := by
  unfold orientedNormSq
  dsimp
  ring

theorem oriented_reversal_det (u v : ℝ × ℝ) :
    orientedDet (-v.1,-v.2) (-u.1,-u.2) = -orientedDet u v := by
  unfold orientedDet
  dsimp
  ring

theorem oriented_reversal_imbalance (u v : ℝ × ℝ) :
    orientedNormSq (-v.1,-v.2)-orientedNormSq (-u.1,-u.2)
      = -(orientedNormSq u-orientedNormSq v) := by
  unfold orientedNormSq
  dsimp
  ring

theorem oriented_lagrange_identity (u v : ℝ × ℝ) :
    orientedDet u v ^ 2 + orientedDot u v ^ 2 =
      orientedNormSq u * orientedNormSq v := by
  unfold orientedDet orientedDot orientedNormSq
  ring

theorem oriented_perpendicular_nonzero_det (u v : ℝ × ℝ)
    (hu : 0 < orientedNormSq u) (hv : 0 < orientedNormSq v)
    (hd : orientedDot u v = 0) : orientedDet u v ≠ 0 := by
  intro hz
  have he := oriented_lagrange_identity u v
  rw [hd,hz] at he
  have hp := mul_pos hu hv
  nlinarith only [he,hp]

/-- Adjacent coincidence and the dot constraint exclude a nontrivial
pair of distinct doubled vertices. -/
theorem oriented_collision_scalar (x y : ℝ) (h : x^2+y^2=0) :
    x=0 ∧ y=0 := by
  constructor
  · nlinarith [sq_nonneg x,sq_nonneg y]
  · nlinarith [sq_nonneg x,sq_nonneg y]

def windingDetector (a b c d h : ℝ) : ℝ :=
  (a+b-h)*(b+c-h)

theorem winding_two_step_invariant (a b c d h : ℝ)
    (hs : a+b+c+d=2*h) :
    windingDetector c d a b h = windingDetector a b c d h := by
  unfold windingDetector
  have h1 : c+d-h = -(a+b-h) := by linarith
  have h2 : d+a-h = -(b+c-h) := by linarith
  rw [h1,h2]
  ring

theorem winding_corner_one (h : ℝ) :
    windingDetector (2*h) 0 0 0 h = -h^2 := by
  unfold windingDetector
  ring

theorem winding_corner_two (h : ℝ) :
    windingDetector 0 (2*h) 0 0 h = h^2 := by
  unfold windingDetector
  ring

theorem winding_corner_three (h : ℝ) :
    windingDetector 0 0 (2*h) 0 h = -h^2 := by
  unfold windingDetector
  ring

theorem winding_corner_four (h : ℝ) :
    windingDetector 0 0 0 (2*h) h = h^2 := by
  unfold windingDetector
  ring

theorem winding_zero_diagonal (a b c d h : ℝ)
    (hz : windingDetector a b c d h=0) :
    a+b=h ∨ b+c=h := by
  unfold windingDetector at hz
  rcases mul_eq_zero.mp hz with h1 | h2
  · left; linarith
  · right; linarith

/-- A zero detector follows from the intermediate-value property of its
image. The topological proof of that property is separate. -/
theorem winding_connected_detector (h : ℝ) (hh : 0 < h)
    (S : Set ℝ)
    (ha : -h^2 ∈ S) (hb : h^2 ∈ S)
    (hinterval : ∀ x y z : ℝ, x ∈ S → y ∈ S → x ≤ z → z ≤ y → z ∈ S) :
    0 ∈ S := by
  apply hinterval (-h^2) (h^2) 0 ha hb
  · nlinarith [sq_nonneg h]
  · exact sq_nonneg h

theorem winding_increment_telescopes (t₁ t₂ t₃ t₄ period : ℝ) :
    (t₂-t₁)+(t₃-t₂)+(t₄-t₃)+(t₁+period-t₄)=period := by ring

theorem winding_inradius_diagonal (d₁ d₂ R : ℝ)
    (h₁ : R ≤ d₁) (h₂ : R ≤ d₂) :
    2*R ≤ d₁+d₂ := by linarith

theorem winding_action_corners (A : ℝ) :
    -(A+0) = -A ∧ -(0+0:ℝ)=0 := by
  constructor <;> ring

theorem winding_action_transfer (A b₁ b₂ : ℝ)
    (hA : 0 ≤ A) (h₁ : b₁ = -A) (h₂ : b₂=0) :
    |b₂-b₁|=A := by
  rw [h₁,h₂]
  have he : (0:ℝ)- -A=A := by ring
  rw [he,abs_of_nonneg hA]

/-- Translating both opposite pairs contributes the same center term. -/
theorem winding_center_cancel (center r s theta : ℝ) :
    (center+r^2*theta)-(center+s^2*theta)=(r^2-s^2)*theta := by ring

theorem winding_angular_budget (A Q V : ℝ)
    (hV : 0 < V) (h : A ≤ Q*V) :
    A/V ≤ Q := by
  exact (div_le_iff₀ hV).2 h

/-- The normalized variance bound loses at most 8/9 at small separations. -/
theorem winding_energy_band (total near far h : ℝ)
    (ht : total=near+far) (hlo : 16/9*h^2 ≤ total)
    (hnear : near ≤ 8/9*h^2) :
    8/9*h^2 ≤ far := by linarith

theorem winding_energy_normalize (far energy h : ℝ)
    (hh : 0 < h) (hf : 8/9*h^2 ≤ far)
    (he : far ≤ energy*h^2) :
    8/9 ≤ energy := by
  have hp : 0 < h^2 := by positivity
  by_contra hn
  have hlt : energy < 8/9 := lt_of_not_ge hn
  have hm := mul_lt_mul_of_pos_right hlt hp
  linarith

theorem winding_disjoint_scale (h k : ℝ) (hh : 0 < h)
    (hk : k ≤ h/10) : k < h/9 := by linarith

theorem winding_spiral_sign_derivative (a b c : ℝ)
    (ha : a-b = -Real.pi) (hb : c = -Real.pi)
    (hc : a+b=c) :
    a = -Real.pi ∧ b=0 := by
  constructor <;> linarith

end SquarePeg
