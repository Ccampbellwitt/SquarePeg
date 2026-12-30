import SquarePeg.ProtectedMidpoint
import SquarePeg.TurnBarrier

/-! Balanced squared distances from one observation point. Adding
the same nonnegative quantity to all four levels always permits
reconstruction. At a strict increase the observation point lies
on the reconstructed circumcircle. -/
noncomputable section
namespace SquarePeg.InflatedRadii

variable {r m p n z : ℝ}

def disc (r m p n : ℝ) := 4*r*p - (m-n)^2

def cost (r m p n : ℝ) :=
  max 0 ((Real.sqrt ((r-p)^2 + (m-n)^2) - (r+p))/2)

theorem cost_nonneg (r m p n : ℝ) : 0 ≤ cost r m p n := le_max_left ..

theorem cost_cont : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) =>
    cost t.1.1 t.1.2 t.2.1 t.2.2 := by
  unfold cost
  fun_prop

theorem cost_cycle (bal : r + p = m + n) :
    cost r m p n = cost m p n r := by
  unfold cost
  rw [bal,show (r-p)^2 + (m-n)^2 = (m-n)^2 + (p-r)^2 by ring]

theorem disc_cycle (bal : r + p = m + n) :
    disc r m p n = disc m p n r := by
  unfold disc
  linear_combination (r+p+m+n)*bal

theorem expansion (r m p n z : ℝ) :
    disc (r+z) (m+z) (p+z) (n+z) =
      (r+p+2*z)^2 - ((r-p)^2+(m-n)^2) := by
  unfold disc
  ring

theorem sufficient (hr : 0 < r) (hp : 0 < p) (hz : 0 ≤ z) :
    cost r m p n ≤ z ↔ 0 ≤ disc (r+z) (m+z) (p+z) (n+z) := by
  rw [expansion,sub_nonneg]
  unfold cost
  constructor
  · intro h
    exact (Real.sqrt_le_iff.mp
      (show Real.sqrt ((r-p)^2 + (m-n)^2) ≤ r+p+2*z by
        linarith [(max_le_iff.mp h).2])).2
  intro h
  have le := Real.sqrt_le_iff.mpr ⟨show 0 ≤ r+p+2*z by positivity,h⟩
  exact max_le hz (by linarith)

theorem no_change (hr : 0 < r) (hp : 0 < p) :
    cost r m p n = 0 ↔ 0 ≤ disc r m p n := by
  have h := sufficient (m := m) (n := n) hr hp (le_refl 0)
  simp only [add_zero] at h
  exact ⟨fun e => h.mp e.le, fun e => le_antisymm (h.mpr e) (cost_nonneg ..)⟩

theorem admissible (hr : 0 < r) (hp : 0 < p) :
    let t := cost r m p n
    0 ≤ disc (r+t) (m+t) (p+t) (n+t) :=
  (sufficient hr hp (cost_nonneg r m p n)).mp le_rfl

theorem critical (h : 0 < cost r m p n) :
    let t := cost r m p n
    disc (r+t) (m+t) (p+t) (n+t) = 0 := by
  dsimp only
  rw [expansion]
  have e : r+p+2*cost r m p n = Real.sqrt ((r-p)^2 + (m-n)^2) := by
    unfold cost at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le]
    ring
  rw [e, Real.sq_sqrt (by positivity),sub_self]

/-- At equality of the radius ratio the square may touch the
observation point with its circumcircle. No strict height is needed. -/
theorem closed_annulus {u w : ℝ} (hu : 0 < u) (width : w^2 ≤ 4*u*(u+w))
    (hr : u ≤ r) (hp : u ≤ p)
    (hm : u ≤ m) (hm' : m ≤ u+w) (hn : u ≤ n) (hn' : n ≤ u+w)
    (bal : r+p = m+n) : cost r m p n = 0 := by
  apply (no_change (hu.trans_le hr) (hu.trans_le hp)).mpr
  have bound (d : ℝ) (hd : 0 ≤ d) (dw : d ≤ w) (ds : 2*u+d ≤ p+r) :
      d^2 ≤ 4*r*p := by
    have base : u*(u+d) ≤ p*r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr),
        mul_le_mul_of_nonneg_left ds hu.le]
    by_cases le : d ≤ 4*u
    · nlinarith [mul_le_mul_of_nonneg_right le hd, sq_nonneg u]
    · have aux : 0 ≤ (w-d)*(w+d-4*u) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  unfold disc
  rcases le_total n m with k|k
  · exact sub_nonneg.mpr (bound (m-n) (by linarith) (by linarith) (by linarith))
  rw [show (m-n)^2 = (n-m)^2 by ring]
  exact sub_nonneg.mpr (bound (n-m) (by linarith) (by linarith) (by linarith))

/-- A normalized auxiliary square. The first vertex is on the
negative imaginary axis, the opposite one in the closed upper
half plane. -/
def south (a : ℝ) : ℂ := ⟨0,-a⟩
def east (a x y : ℝ) : ℂ := ⟨(x+y+a)/2,(y-a-x)/2⟩
def north (x y : ℝ) : ℂ := ⟨x,y⟩
def west (a x y : ℝ) : ℂ := ⟨(x-y-a)/2,(y-a+x)/2⟩

structure Fits (r m p n a x y : ℝ) : Prop where
  pos : 0 < a
  top : 0 ≤ y
  low : a^2 = r
  high : x^2 + y^2 = p
  split : 2*a*x = m-n
  bal : r+p = m+n

def abscissa (r m n : ℝ) : ℝ := (m-n) / (2*Real.sqrt r)
def height (r m p n : ℝ) : ℝ := Real.sqrt (p-abscissa r m n ^ 2)

theorem realize (hr : 0 < r) (bal : r+p = m+n) (adm : 0 ≤ disc r m p n) :
    Fits r m p n (Real.sqrt r) (abscissa r m n) (height r m p n) := by
  have ha := Real.sqrt_pos.mpr hr
  have ha2 := Real.sq_sqrt hr.le
  have rel : 2*Real.sqrt r*abscissa r m n = m-n :=
    mul_div_cancel₀ _ (by positivity)
  have ok : abscissa r m n ^ 2 ≤ p := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
    rw [show 4*r*abscissa r m n^2 = (m-n)^2 by
      rw [← rel, mul_pow, mul_pow, ha2]; ring]
    exact sub_nonneg.mp adm
  refine ⟨ha,Real.sqrt_nonneg _,ha2,?_,rel,bal⟩
  unfold height
  rw [Real.sq_sqrt (sub_nonneg.mpr ok)]
  ring

theorem proxy (hr : 0 < r) (hp : 0 < p) (bal : r+p = m+n) :
    let t := cost r m p n
    Fits (r+t) (m+t) (p+t) (n+t)
      (Real.sqrt (r+t)) (abscissa (r+t) (m+t) (n+t)) (height (r+t) (m+t) (p+t) (n+t)) := by
  have h := cost_nonneg r m p n
  exact realize (by linarith) (by linarith) (admissible hr hp)

variable {a x y : ℝ}

theorem Fits.radii (h : Fits r m p n a x y) :
    Complex.normSq (south a) = r ∧ Complex.normSq (east a x y) = m ∧
    Complex.normSq (north x y) = p ∧ Complex.normSq (west a x y) = n := by
  simp only [Complex.normSq_apply, south, east, north, west]
  constructor
  · nlinarith only [h.low]
  constructor
  · nlinarith only [h.low,h.high,h.split,h.bal]
  constructor
  · nlinarith only [h.high]
  nlinarith only [h.low,h.high,h.split,h.bal]

theorem Fits.diameter (h : Fits r m p n a x y) :
    disc r m p n = 4*r*y^2 := by
  unfold disc
  rw [← h.high,← h.split,← h.low]
  ring

theorem Fits.tangent (h : Fits r m p n a x y) (cl : disc r m p n = 0) : y = 0 := by
  rw [h.diameter,← h.low] at cl
  have ha := h.pos
  by_contra hn
  exact (show 0 < 4 * a^2 * y^2 by positivity).ne' cl

theorem Fits.order (h : Fits r m p n a x y) : north x y ≠ south a := by
  intro e
  have k : y = -a := congrArg Complex.im e
  linarith [h.pos,h.top]

theorem Fits.side (h : Fits r m p n a x y) :
    (r+p)/2 ≤ Complex.normSq (east a x y - south a) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, east, south]
  nlinarith only [h.low,h.high,mul_nonneg h.pos.le h.top]

/-- With no change of levels, hitting the four targets after one
similarity produces the required noncollapsed square. -/
theorem Fits.square (h : Fits r m p n a x y) {G : Set ℂ}
    {O u : ℂ} (hu : u ≠ 0)
    (d : O + u * south a ∈ G) (e : O + u * east a x y ∈ G)
    (b : O + u * north x y ∈ G) (f : O + u * west a x y ∈ G) :
    Exchange.HasCenteredSquare G := by
  have ort : west a x y - east a x y = Complex.I * (north x y - south a) := by
    apply Complex.ext <;> simp [south,north,east,west,Complex.mul_re,Complex.mul_im] <;> ring
  have mid : west a x y + east a x y = north x y + south a := by
    apply Complex.ext <;> simp [south,north,east,west] <;> ring
  refine Exchange.square_of_centered_diagonals d e b f ?_ ?_ ?_
  · rw [add_sub_add_left_eq_sub,← mul_sub]
    exact mul_ne_zero hu (sub_ne_zero.mpr h.order)
  · rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← mul_sub,ort]
    ring
  linear_combination u*mid

theorem unscaled (hr : 0 < r) (hp : 0 < p) (bal : r+p = m+n)
    (zero : cost r m p n = 0) :
    Fits r m p n (Real.sqrt r) (abscissa r m n) (height r m p n) :=
  realize hr bal ((no_change hr hp).mp zero)

/-- Within the closed circumdisk a common distance floor gives
twice its square as a lower bound for the squared side. -/
theorem Fits.side_floor (h : Fits r m p n a x y) {u : ℝ}
    (hr : u ≤ r) (hp : u ≤ p) (hm : u ≤ m) (hn : u ≤ n) :
    2*u ≤ Complex.normSq (east a x y - south a) := by
  have eq : 4*r*y^2 = 4*r*p-(m-n)^2 := h.diameter.symm
  have lower : 4*u-(r+p) ≤ 2*a*y := by
    have nn := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h.pos.le) h.top
    by_contra! lt
    have ge := mul_self_lt_mul_self nn lt
    have w : 0 ≤ (r+p-2*u)*(6*u-(r+p)) :=
      mul_nonneg (by linarith) (by linarith)
    have g := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hp)
    have k := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hn)
    have t : (m-n)^2 ≤ (r+p-2*u)^2 := by rw [h.bal]; nlinarith only [k]
    rw [← h.low] at eq
    have f : (2*a*y)*(2*a*y) = 4*r*p-(m-n)^2 := by
      rw [← h.low]; nlinarith only [eq]
    nlinarith only [f,ge,g,w,t]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,east,south]
  nlinarith only [lower,h.low,h.high]

end SquarePeg.InflatedRadii
end
