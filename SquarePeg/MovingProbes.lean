import SquarePeg.GapSector
import SquarePeg.ContactPasting

/-! # Polar constraints with a moving interior point

The odd-degree calculation is on paper. The first two lemmas take essentiality
as input. The scalar inequalities below concern the original boundary points.
-/
noncomputable section
namespace SquarePeg.MovingProbes
open RelativePhase Set

theorem moving_target {X : Type*} [TopologicalSpace X]
    {F : X → Circle} (cf : Continuous F) (he : Essential ∅ F)
    {a : X → ℝ} (ca : Continuous a) : ∃ x, F x = Circle.exp (a x) := by
  let J : X → Circle := fun x => F x / Circle.exp (a x) * Circle.exp Real.pi
  have cj : Continuous J := (cf.div' (Circle.exp.continuous.comp ca)).mul continuous_const
  have ej : Essential ∅ J := by
    apply (essential_iff_of_correction (F := F) (G := J)
      ((continuous_const (y := Real.pi)).sub ca) ?_ (by simp)).mp he
    intro x
    rw [Circle.exp_sub]
    unfold J
    apply mul_right_cancel (b := F x)
    rw [div_mul_cancel]
    simp only [div_eq_mul_inv]
    ac_rfl
  obtain ⟨x,hx⟩ := hit ej cj (by simp) _ Circle.exp_pi_ne_one
  have one : F x / Circle.exp (a x) = 1 := by
    apply mul_right_cancel (b := Circle.exp Real.pi)
    simpa [J] using hx
  exact ⟨x,div_eq_one.mp one⟩

theorem phase_component {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Circle} (cf : Continuous F) (he : Essential ∅ F) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧
      ∀ a : C → ℝ, Continuous a → ∃ x : C, F x.val = Circle.exp (a x) := by
  obtain ⟨x,h⟩ := essential_component he cf
  exact ⟨connectedComponent x,isClosed_connectedComponent.isCompact,
    isConnected_connectedComponent,fun _ c => moving_target (cf.comp continuous_subtype_val) h c⟩

/-! ## The linear radial deformation at 225 degrees -/

theorem concentration {s a b h : ℝ} (hs : s^2=2) (hp : 1<s)
    (ha : 0≤a) (hb : 0≤b) (hh : 0<h) :
    a < a+s*b+h ∧ b < a+s*b+h ∧ s*a+b+h < s*(a+s*b+h) := by
  have e : s*(a+s*b+h) = s*a+2*b+s*h := by linear_combination b*hs
  have p := mul_le_mul_of_nonneg_right hp.le hb
  refine ⟨by linarith,by linarith,?_⟩
  linarith [mul_lt_mul_of_pos_right hp hh]

theorem tracking {s a b h r : ℝ} (hs : 0 < s) (ha : r ≤ a)
    (hb : r ≤ b) (hh : 0 < h) : (1+s)*r < a+s*b+h := by
  linarith [mul_le_mul_of_nonneg_left hb hs.le]

theorem arm_bounds {s H b : ℝ} (hs : s^2=2) (hb : 0<b) (hh : b<s*H) :
    H^2 ≤ 2*(H^2+b^2-s*H*b) ∧ H^2+b^2-s*H*b < H^2 := by
  constructor
  · have e : (s*b-H)^2=2*b^2-2*s*b*H+H^2 := by linear_combination b^2*hs
    linarith [sq_nonneg (s*b-H)]
  · linarith [mul_lt_mul_of_pos_left hh hb]

theorem corner_products (m t d : ℝ) :
    (-t)*(m-d)+m*(t+d)=d*(m+t) ∧
    m*(m-d)+t*(t+d)=m^2+t^2-d*(m-t) := by
  constructor <;> ring

theorem acute_band {s a t h : ℝ} (hs : s^2=2) (hp : 1<s)
    (ha : 0≤a) (ht : 0≤t) (hne : 0<a+t) (hh : 0<h) :
    let m := a+t+h
    let d := (1-s/2)*h
    0 < d*(m+t) ∧ (1+s)*(d*(m+t)) < m^2+t^2-d*(m-t) := by
  dsimp
  have small : s<2 := by nlinarith
  constructor
  · exact mul_pos (mul_pos (by linarith) hh) (by linarith)
  · have e : (a+t+h)^2+t^2-(1-s/2)*h*(a+t+h-t) -
        (1+s)*((1-s/2)*h*(a+t+h+t)) =
        (a+t)^2+t^2+a*h+(2-s)*t*h := by
      linear_combination h*(a+2*t+h)/2*hs
    linarith [sq_pos_of_pos hne,sq_nonneg t,mul_nonneg ha hh.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr small.le) ht) hh.le]

/-! ## Squared radial deformation and angular control -/

theorem transfer {a b y u v T e : ℝ}
    (hw : u^2=a^2+T) (hx : v^2=b^2+T)
    (hy : y^2+T=u^2+2*v^2+e) :
    y^2-a^2-2*b^2=2*T+e := by linarith

theorem power_balance {a b y z u v T e : ℝ}
    (hw : u^2=a^2+T) (hx : v^2=b^2+T)
    (hy : y^2+T=u^2+2*v^2+e) (hz : z^2+T=v^2+2*u^2+e) :
    y^2+a^2=z^2+b^2 := by
  linarith [transfer hw hx hy,transfer hx hw hz]

theorem excess_bound {a b y u v T e : ℝ}
    (hw : u^2=a^2+T) (hx : v^2=b^2+T)
    (hy : y^2+T=u^2+2*v^2+e) (ht : 0<T) (he : 0≤e) :
    a^2+2*b^2<y^2 := by linarith [transfer hw hx hy]

theorem central_angle {s u v c : ℝ} (hs : 0<s) :
    (2*s+3*c)*u*v ≤ s*(u^2+v^2)+3*u*v*c := by
  linarith [mul_nonneg hs.le (sq_nonneg (u-v))]

theorem angle_products {s u v c d : ℝ} (hs : s^2=2) (hc : c^2+d^2=1) :
    (u+s*v*c)*(s*u+v*c)+(s*v*d)*(v*d)=s*(u^2+v^2)+3*u*v*c ∧
    (s*v*d)*(s*u+v*c)-(u+s*v*c)*(v*d)=u*v*d := by
  constructor
  · linear_combination u*v*c*hs+s*v^2*hc
  · linear_combination u*v*d*hs

/-! ## At 180 degrees the restored points overhang the base -/

theorem longer {u a T : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (ht : 0<T) (he : u^2=a^2+T) : a<u := by nlinarith

theorem depth_margin {a b u v T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0<T)
    (hw : u^2=a^2+T) (hx : v^2=b^2+T) :
    (a+b)^2 < (u+v)^2-T := by
  have ua := longer ha hu ht hw
  have vb := longer hb hv ht hx
  linarith [mul_le_mul ua.le vb.le hb hu]

theorem overhang {v b H T k : ℝ}
    (hv : v^2=b^2+T) (hk : (v^2+H^2)*k^2=v^2+H^2-T) :
    (v^2+H^2)*((v*k)^2-b^2)=T*H^2 ∧
    (v^2+H^2)*((H*k)^2-(H^2-T))=T*v^2 := by
  constructor
  · linear_combination v^2*hk+(v^2+H^2)*hv
  · linear_combination H^2*hk

theorem restored_corner {v b H T k L : ℝ}
    (hv : v^2=b^2+T) (hk : (v^2+H^2)*k^2=v^2+H^2-T)
    (ht : 0<T) (hh : 0<H) (hp : 0<v) (hs : 0≤k)
    (hl : L^2<H^2-T) : b<v*k ∧ L<H*k := by
  obtain ⟨hx,hy⟩ := overhang hv hk
  have p : 0<(v*k)^2-b^2 :=
    pos_of_mul_pos_right (hx.symm ▸ mul_pos ht (sq_pos_of_pos hh)) (by positivity)
  have q : 0<(H*k)^2-(H^2-T) :=
    pos_of_mul_pos_right (hy.symm ▸ mul_pos ht (sq_pos_of_pos hp)) (by positivity)
  constructor <;> nlinarith [mul_nonneg hp.le hs,mul_nonneg hh.le hs]

theorem oblique {x y L : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : x^2+y^2=1) (hl : 0<L) : L<L*(x+y) := by
  have h : 1<x+y := by nlinarith [mul_pos hx hy]
  simpa using mul_lt_mul_of_pos_left h hl

theorem strip_impossible {a b r width : ℝ} (ha : r≤a) (hb : r≤b)
    (hw : a+b<width) (hs : width≤2*r) : False := by linarith

/-! ## The direction (1, sqrt 2) gives three actual square vertices -/

theorem true_triangle {s a b h : ℝ} (hs : s^2=2) :
    let x : ℂ := ↑(-s*b/2)*(1+Complex.I)
    let y : ℂ := -Complex.I*↑(a+s*b+h)
    let z : ℂ := ↑(s*a+b+s*h)*↑(s/2)*(1-Complex.I)
    let p : ℂ := ↑(a+h)
    x-z = Complex.I*(p-y) ∧ x+z-y-p=0 := by
  have e := GapSector.polar_square (a := a+h) (b := b) hs
  rw [show a+h+s*b=a+s*b+h by ring,show s*(a+h)+b=s*a+b+s*h by ring] at e
  exact e

theorem radial_segment {a h : ℝ} (ha : 0<a) (hh : 0<h) :
    0<a/(a+h) ∧ a/(a+h)<1 ∧ a/(a+h)*(a+h)=a :=
  ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith),
    div_mul_cancel₀ a (by positivity)⟩

theorem diagonal_disk (A t : ℝ) :
    (-t-A/2)^2+(-t+(A+2*t)/2)^2=(A^2+(A+2*t)^2)/4 ∧
    (A+t-A/2)^2+(-(A+t)+(A+2*t)/2)^2=(A^2+(A+2*t)^2)/4 := by
  constructor <;> ring

theorem interior_mark {a h H : ℝ} (ha : 0<a) (hh : 0<h) :
    (a-(a+h)/2)^2+(H/2)^2<((a+h)^2+H^2)/4 := by
  linarith [mul_pos ha hh]

theorem side_formula {s A b : ℝ} (hs : s^2=2) :
    (A+s*b/2)^2+(s*b/2)^2=A^2+s*A*b+b^2 := by
  linear_combination b^2/2*hs

theorem side_lower {s a b h r : ℝ} (hs : 0<s) (hr : 0<r)
    (ha : r≤a) (hb : r≤b) (hh : 0<h) :
    (2+s)*r^2 < (a+h)^2+s*(a+h)*b+b^2 := by
  have hx : r<a+h := by linarith
  have he := mul_le_mul_of_nonneg_left (mul_le_mul hx.le hb hr.le
    (hr.le.trans hx.le)) hs.le
  linarith [pow_lt_pow_left₀ hx hr.le (by norm_num : (2:ℕ) ≠ 0),
    pow_le_pow_left₀ hr.le hb 2]

theorem upper_radius {s a b h : ℝ} (hs : s^2=2) (hb : 0<b) :
    s*(a+h)+b < s*(a+s*b+h) := by
  have e : s*(a+s*b+h)=s*(a+h)+2*b := by linear_combination b*hs
  linarith

theorem attached {a h : ℝ} (ha : 0<a) (hh : 0<h) :
    0 < a ∧ a < a+h ∧ a^2 < (a+h)^2 :=
  ⟨ha,by linarith,by nlinarith⟩

/-! ## Half turn with adjustable width and depth -/

theorem box_transfer {a b h p q k : ℝ} (ha : 0<a) (hb : 0<b)
    (hh : 0<h) (hp : 0≤p) (hq : 0≤q) (hk : 0≤k)
    (he : p+q+k=h) :
    0<a+b ∧ a+b≤a+b+p+q ∧ a+b+p+q≤a+b+h ∧ a+b<a+b+h :=
  ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem rectangle_diagonals (a b h : ℝ) :
    let D := a+b+h
    let w : ℂ := a
    let x : ℂ := -↑b
    let y : ℂ := -↑b-Complex.I*↑D
    let z : ℂ := ↑a-Complex.I*↑D
    x+z-y-w=0 ∧ w-y=↑(a+b)+Complex.I*↑D ∧
      x-z= -↑(a+b)+Complex.I*↑D := by
  simp only [Complex.ofReal_add]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem rectangle_defect {L h : ℝ} (hl : 0<L) (hh : 0<h) :
    L^2+(L+h)^2=(-L)^2+(L+h)^2 ∧
      L*(-L)+(L+h)*(L+h)=h*(2*L+h) ∧ 0<h*(2*L+h) :=
  ⟨by ring,by ring,by positivity⟩

theorem central_overhang (a b h : ℝ) :
    (a+h/2)+(-b-h/2)=a-b ∧ (a+h/2)-(-b-h/2)=a+b+h := by
  constructor <;> ring

theorem half_turn_leg {a b r h : ℝ} (ha : r≤a) (hb : r≤b) (hh : 0<h) :
    2*r ≤ a+b ∧ 2*r<a+b+h := by
  constructor <;> linarith

theorem uniform_base {a b d : ℝ} (ha : d≤a) (hb : 0≤b) :
    d≤a+b := by linarith

/-! ## Equal diagonal lengths from a rectangle to the perpendicular case -/

theorem trapezoid_diagonals (L p D : ℝ) :
    let w : ℂ := L
    let x : ℂ := 0
    let y : ℂ := -↑p-Complex.I*↑D
    let z : ℂ := ↑(L+p)-Complex.I*↑D
    x+z-y-w=2*↑p ∧ w-y=↑(L+p)+Complex.I*↑D ∧
      x-z= -↑(L+p)+Complex.I*↑D := by
  simp only [Complex.ofReal_add]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem trapezoid_products (L h u : ℝ) :
    let d := L+(1-u)*h
    let p := u*h
    (L+p)^2+d^2=(-(L+p))^2+d^2 ∧
    (L+p)*(-(L+p))+d*d=(1-2*u)*h*(2*L+h) := by
  dsimp
  constructor <;> ring

theorem common_zero {L h u : ℝ} (hl : 0<L) (hh : 0≤h) :
    (u*h=0 ∧ (1-2*u)*h*(2*L+h)=0) ↔ h=0 := by
  constructor
  · rintro ⟨hp,hd⟩
    have e := (mul_eq_zero.mp hd).resolve_right (show 2*L+h≠0 by linarith)
    linarith
  · intro e
    simp [e]

theorem protected_box {L h u : ℝ} (hl : 0<L) (hh : 0≤h)
    (hu : 0≤u) (hv : u≤1) :
    L≤L+2*(u*h) ∧ L≤L+(1-u)*h ∧
      L≤L+u*h ∧ 0<L+(1-u)*h := by
  have e := mul_nonneg hu hh
  have d := mul_nonneg (sub_nonneg.mpr hv) hh
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

end SquarePeg.MovingProbes
end
