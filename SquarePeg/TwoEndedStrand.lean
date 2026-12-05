import SquarePeg.AngularProfileRigidity

namespace SquarePeg

/-! Exact algebra and rational estimates for the anchored square contact
and two-ended graph criterion. Banach, Miranda, IVT and extraction of
the required geometric configuration are not formalized here. -/

theorem strand_square_equal_side (h d : ℝ) :
    (-h)^2+(-d)^2=d^2+(-h)^2 := by ring

theorem strand_square_dot_zero (h d : ℝ) :
    (-d)*(-h)+h*(-d)=0 := by ring

theorem strand_square_noncollapse (h d : ℝ) (hh : 0 < h) :
    0 < h^2+d^2 := by positivity

theorem strand_contact_transform (a b c : ℝ)
    (h1 : a=0) (h2 : a-b=0) (h3 : c+a-b=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  exact ⟨h1,by linarith,by linarith⟩

theorem strand_contact_second (Y h d f₀ f₁ : ℝ) :
    (Y+h-f₀)-(Y+h-d-f₁)=d-f₀+f₁ := by ring

theorem strand_contact_third (Y h d f₀ f₁ g : ℝ) :
    (Y-d-g)+(Y+h-f₀)-(Y+h-d-f₁)=Y-g-f₀+f₁ := by ring

theorem strand_reverse_coordinates (X Y h d : ℝ) :
    (X-h)+(-d)=X-d-h ∧ (Y-d)+h=Y+h-d ∧
    (X-h)+(-d)+h=X-d ∧ (Y-d)+h-(-d)=Y+h ∧
    (X-h)+h=X ∧ (Y-d)-(-d)=Y := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem strand_gap_error_identity (X Y d f₀ f₁ f₂ f₃ g : ℝ)
    (hd : d=f₂-f₃) :
    Y-d-g=(f₁-g)-(f₀-Y)+(f₀-f₂)+(f₃-f₁) := by linarith

theorem strand_gap_error_budget (e₀ e₁ L d : ℝ)
    (hL : 0 ≤ L) (he₀ : |e₀| ≤ L*|d|) (he₁ : |e₁| ≤ L*|d|) :
    |e₀+e₁| ≤ 2*L*|d| := by
  calc
    |e₀+e₁| ≤ |e₀|+|e₁| := abs_add_le _ _
    _ ≤ 2*L*|d| := by linarith

theorem strand_height_positive (G h : ℝ)
    (hG : 0 < G) (he : |h-G| ≤ |h|/100) :
    0 < h := by
  by_contra hn
  have hh : h ≤ 0 := le_of_not_gt hn
  have he' := (abs_le.mp he).1
  rw [abs_of_nonpos hh] at he'
  linarith

theorem strand_height_bounds (G h : ℝ)
    (hh : 0 < h) (he : |h-G| ≤ |h|/100) :
    G/(101/100) ≤ h ∧ h ≤ G/(99/100) := by
  rw [abs_of_pos hh] at he
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> linarith

theorem strand_vertical_difference (u v eta : ℝ)
    (hu : u ≤ eta+v/10) (hv : v ≤ v/5+u/10) :
    v ≤ 10*eta/79 ∧ u ≤ 80*eta/79 := by
  constructor <;> linarith

theorem strand_anchor_rise_height (dh eta v : ℝ)
    (hη : 0 < eta) (hv : v ≤ 10*eta/79)
    (h : dh ≤ -eta+v/10) :
    dh ≤ -(78/79)*eta ∧ dh < 0 := by
  constructor <;> linarith

theorem strand_vertical_contact_margin (r eta u v : ℝ)
    (hu : u ≤ 80*eta/79) (hv : v ≤ 10*eta/79)
    (hr : eta-v-u/10 ≤ r) :
    61*eta/79 ≤ r := by linarith

theorem strand_connector_negative (R W delta h : ℝ)
    (hW : W ≤ delta) (hδ : 0 < delta)
    (hh : (99/100)*h ≤ W+delta) (hR : R ≤ -delta+h/5) :
    R < 0 := by linarith

theorem strand_horizontal_height_bound (u v dx : ℝ)
    (hdx : 0 ≤ dx)
    (hu : u ≤ dx/5+v/10) (hv : v ≤ dx/5+v/5+u/10) :
    u ≤ (2/7)*dx := by linarith

theorem strand_right_contact_increasing (x y hx hy : ℝ)
    (hxy : x < y) (hb : |hy-hx| ≤ (2/7)*(y-x)) :
    x+hx < y+hy := by
  have h := (abs_le.mp hb).1
  linarith

theorem strand_left_connector_domain (X h H b : ℝ)
    (hX : 0 ≤ X ∧ X ≤ H) (hh : 0 < h ∧ h ≤ H)
    (hb : 2*H < b) :
    0 < X+h ∧ X+h < b := by
  constructor <;> linarith [hX.1,hX.2,hh.1,hh.2]

theorem strand_right_connector_domain (X h H b : ℝ)
    (hX : b-H ≤ X ∧ X ≤ b) (hh : 0 < h ∧ h ≤ H)
    (hb : 2*H < b) :
    0 < X-h ∧ X-h < b := by
  constructor <;> linarith [hX.1,hX.2,hh.1,hh.2]

theorem strand_reversed_domain (x b h h' : ℝ)
    (hx : 0 ≤ x) (hh : x+h=b) (hpos : 0 < h') (hr : h' < h) :
    0 < x+h' ∧ x+h' < b := by
  constructor <;> linarith

end SquarePeg
