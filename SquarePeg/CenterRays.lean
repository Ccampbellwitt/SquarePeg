import SquarePeg.InflatedRadii

/-! Four genuine points on consecutive rays of spacing π/4.
Both residuals use the same diagonal. A zero of either one alone
gives a true right triangle. The other measures signed distance
along the remaining ray, with no assumed order on radial visits. -/
noncomputable section
namespace SquarePeg.CenterRays
open InflatedRadii

variable {a b c d r t : ℝ}

def k : ℝ := Real.sqrt 2
theorem k_pos : 0 < k := Real.sqrt_pos.mpr (by norm_num)
theorem kk : k^2 = 2 := Real.sq_sqrt (by norm_num)
theorem one_lt : 1 < k := by nlinarith [kk,k_pos]

def X (a b c : ℝ) := k*b - (a+c)
def Y (a c d : ℝ) := c-a-k*d

def balanced (a b c d : ℝ) := a^2+c^2 = b^2+d^2

theorem radial_identity (a b c d : ℝ) :
    X a b c * (k*b+a+c) - Y a c d * (c-a+k*d) =
    2*(b^2 + d^2 - (a^2+c^2)) := by
  unfold X Y
  linear_combination (b^2+d^2)*kk

theorem radial_change (a b c d : ℝ) :
    X a b c + Y a c d = k*(b-d-k*a) ∧
    Y a c d - X a b c = k*(k*c-b-d) := by
  unfold X Y
  constructor
  · linear_combination a*kk
  linear_combination -c*kk

/-- After reindexing immediately past the long gap. -/
structure Exceptional (a b c d : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  pd : 0 < d
  sum : balanced a b c d
  ac : a < c
  high : 2*a*c < b^2-d^2

theorem Exceptional.positive (h : Exceptional a b c d) :
    0 < X a b c ∧ 0 < Y a c d := by
  have eq := h.sum
  unfold balanced at eq
  have kb := mul_pos k_pos h.pb
  have kd := mul_pos k_pos h.pd
  constructor
  · apply sub_pos.mpr
    by_contra! e
    have ne := mul_self_le_mul_self kb.le e
    nlinarith only [eq,h.high,ne,congrArg (fun x : ℝ => x*b^2) kk]
  apply sub_pos.mpr
  by_contra! e
  have ne := mul_self_le_mul_self (sub_nonneg.mpr h.ac.le) e
  nlinarith only [eq,h.high,ne,congrArg (fun x : ℝ => x*d^2) kk]

theorem Exceptional.inflated (h : Exceptional a b c d) :
    0 < cost (a^2) (b^2) (c^2) (d^2) := by
  apply lt_of_le_of_ne (cost_nonneg ..)
  intro e
  have q := (no_change (sq_pos_of_pos h.pa) (sq_pos_of_pos h.pc)).mp e.symm
  unfold disc at q
  nlinarith only [q,mul_self_lt_mul_self (mul_nonneg (mul_nonneg (by norm_num) h.pa.le)
    h.pc.le) h.high]

theorem Exceptional.other (h : Exceptional a b c d) :
    d < b ∧ 2*b*d < c^2-a^2 := by
  have db : d < b := by
    by_contra! le
    nlinarith [h.high,mul_pos h.pa h.pc,mul_self_le_mul_self h.pb.le le]
  refine ⟨db,?_⟩
  have l := (no_change (m := c^2) (n := a^2) (sq_pos_of_pos h.pb) (sq_pos_of_pos h.pd))
  have e := h.inflated
  rw [cost_cycle h.sum] at e
  have lt := lt_of_not_ge (mt l.mpr e.ne')
  unfold disc at lt
  by_contra! bad
  have z : 0 ≤ c^2-a^2 := by nlinarith [h.pa,h.ac]
  nlinarith only [lt,mul_self_le_mul_self z bad]

theorem farther (ha : r ≤ a) (hd : r ≤ d)
    (x : 0 ≤ X a b c) (y : 0 ≤ Y a c d) (strict : 0 < X a b c ∨ 0 < Y a c d) :
    (1+k)*r < b ∧ (1+k)*r ≤ c := by
  unfold X Y at *
  have kd := mul_le_mul_of_nonneg_left hd k_pos.le
  have bound : k*((1+k)*r) < k*b := by
    rw [show k*((1+k)*r) = k*r + 2*r by linear_combination r*kk]
    rcases strict with s|s <;> linarith only [ha,kd,x,y,s]
  exact ⟨lt_of_mul_lt_mul_left bound k_pos.le,by linarith⟩

theorem Exceptional.away (h : Exceptional a b c d) (ha : r ≤ a) (hd : r ≤ d) :
    (1+k)*r < b ∧ (1+k)*r < c := by
  obtain ⟨x,y⟩ := h.positive
  refine ⟨(farther ha hd x.le y.le (Or.inl x)).1,?_⟩
  unfold Y at y
  linarith [mul_le_mul_of_nonneg_left hd k_pos.le]

theorem Exceptional.comparable (h : Exceptional a b c d) :
    b < k*c ∧ c < k*b := by
  have eq := h.sum
  unfold balanced at eq
  have ac := h.ac
  have db := h.other.1
  constructor
  · by_contra! e
    nlinarith only [eq,sq_nonneg d,mul_self_lt_mul_self h.pa.le ac,
      mul_self_le_mul_self (mul_pos k_pos h.pc).le e,congrArg (fun x : ℝ => x*c^2) kk]
  by_contra! e
  nlinarith only [eq,sq_nonneg a,mul_self_lt_mul_self h.pd.le db,
    mul_self_le_mul_self (mul_pos k_pos h.pb).le e,congrArg (fun x : ℝ => x*b^2) kk]

/-- In the first quadrant a single phase equation is the true
balance test. It can be moved without retaining a radius sign
elsewhere on the rest of the phase circle. -/
def direction (a b c d : ℝ) : ℝ × ℝ :=
  (k*d + max 0 (c-a), k*b+a+c)

theorem ray_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Exceptional a b c d ↔
    0 < X a b c ∧ 0 < Y a c d ∧
    X a b c * (direction a b c d).2 = Y a c d * (direction a b c d).1 := by
  have id := radial_identity a b c d
  have kd := mul_pos k_pos hd
  constructor
  · intro h
    refine ⟨h.positive.1,h.positive.2,?_⟩
    simp only [direction,max_eq_right (sub_nonneg.mpr h.ac.le)]
    rw [← h.sum] at id
    linarith
  rintro ⟨x,y,eq⟩
  have ca : a < c := by unfold Y at y; linarith
  simp only [direction,max_eq_right (sub_nonneg.mpr ca.le)] at eq
  have bal : a^2+c^2 = b^2+d^2 := by linarith
  refine ⟨ha,hb,hc,hd,bal,ca,?_⟩
  unfold X at x
  have ge := mul_self_lt_mul_self (add_pos ha hc).le (sub_pos.mp x)
  nlinarith only [ge,bal,congrArg (fun z : ℝ => z*b^2) kk]

def first (a : ℝ) : ℂ := ⟨a,0⟩
def middle (b : ℝ) : ℂ := ⟨k*b/2,k*b/2⟩
def next (c : ℝ) : ℂ := ⟨0,c⟩
def last (d : ℝ) : ℂ := ⟨-k*d/2,k*d/2⟩

/-- X and Y are exactly the two missing corners on AC.
Both complex identities are in one frame. -/
theorem predictions (a b c d : ℝ) :
    middle b - (first a + next c - Complex.I * (next c - first a))/2 =
        (X a b c : ℂ) * (1+Complex.I)/2 ∧
    last d - (first a + next c + Complex.I * (next c - first a))/2 =
        (Y a c d : ℂ) * (1-Complex.I)/2 := by
  constructor <;> apply Complex.ext <;>
    simp [first,middle,next,last,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.normSq_apply,X,Y] <;> ring

theorem norm_rays (a b c d : ℝ) :
    Complex.normSq (first a) = a^2 ∧ Complex.normSq (middle b) = b^2 ∧
    Complex.normSq (next c) = c^2 ∧ Complex.normSq (last d) = d^2 := by
  simp only [first,middle,next,last,Complex.normSq_apply]
  refine ⟨by ring,?_,by ring,?_⟩
  · linear_combination b^2/2*kk
  linear_combination d^2/2*kk

theorem equal_diagonals (h : balanced a b c d) :
    Complex.normSq (next c - first a) = Complex.normSq (last d - middle b) := by
  simp only [first,middle,next,last,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  unfold balanced at h
  linear_combination h - (b^2 + d^2)/2*kk

/-- The same order, orientation and scale give an actual square
when both residuals vanish. No sign restriction is needed. -/
theorem zero {G : Set ℂ} {O u : ℂ} (hu : u ≠ 0) (ha : 0 < a)
    (hA : O + u * first a ∈ G) (hB : O + u * middle b ∈ G)
    (hC : O + u * next c ∈ G) (hD : O + u * last d ∈ G)
    (ex : X a b c = 0) (ey : Y a c d = 0) : Exchange.HasCenteredSquare G := by
  obtain ⟨bx,dy⟩ := predictions a b c d
  simp only [ex,ey,Complex.ofReal_zero,zero_mul,zero_div,sub_eq_zero] at bx dy
  refine Exchange.square_of_centered_diagonals hA hB hC hD ?_ ?_ ?_
  · rw [add_sub_add_left_eq_sub,← mul_sub]
    refine mul_ne_zero hu (sub_ne_zero.mpr ?_)
    intro eq
    exact ha.ne (congrArg Complex.re eq)
  · rw [bx,dy]
    ring
  rw [bx,dy]
  ring

theorem quadrant (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < (direction a b c d).1 ∧ 0 < (direction a b c d).2 :=
  ⟨add_pos_of_pos_of_nonneg (mul_pos k_pos hd) (le_max_left ..),
    add_pos (add_pos (mul_pos k_pos hb) ha) hc⟩

/-- Recut along the other diagonal, retaining the very same marks. -/
theorem other_predictions (a b c d : ℝ) :
    first a - (middle b + last d + Complex.I * (last d - middle b))/2 =
        -((X a b c + Y a c d : ℝ) : ℂ)/2 ∧
    next c - (middle b + last d - Complex.I * (last d - middle b))/2 =
        Complex.I * ((Y a c d - X a b c : ℝ) : ℂ)/2 := by
  constructor <;> apply Complex.ext <;>
    simp [first,middle,next,last,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.normSq_apply,X,Y] <;> ring

/-- At the exact minimal increase, an exceptional quadruple becomes
a square on its original four rays. -/
theorem Exceptional.restore (h : Exceptional a b c d) :
    let z := cost (a^2) (b^2) (c^2) (d^2)
    let A := Real.sqrt (a^2+z)
    let B := Real.sqrt (b^2+z)
    let C := Real.sqrt (c^2+z)
    let D := Real.sqrt (d^2+z)
    X A B C = 0 ∧ Y A C D = 0 := by
  intro z A B C D
  have hz : 0 < z := h.inflated
  have ha : A^2 = a^2+z := Real.sq_sqrt (by positivity)
  have hb : B^2 = b^2+z := Real.sq_sqrt (by positivity)
  have hc : C^2 = c^2+z := Real.sq_sqrt (by positivity)
  have hd : D^2 = d^2+z := Real.sq_sqrt (by positivity)
  have pa : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have pb : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have pc : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have pd : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have e : disc (a^2+z) (b^2+z) (c^2+z) (d^2+z) = 0 := critical h.inflated
  unfold disc at e
  rw [← ha,← hc] at e
  have rel : (2*A*C)^2 = (b^2-d^2)^2 := by nlinarith only [e]
  have s : 0 < b^2-d^2 := lt_trans (by have := h.pa; have := h.pc; positivity) h.high
  have diff : 2*A*C = b^2-d^2 := (sq_eq_sq₀ (by positivity) s.le).mp rel
  have ac : A < C := by
    by_contra! le
    nlinarith only [ha,hc,mul_self_le_mul_self pc.le le,mul_self_lt_mul_self h.pa.le h.ac]
  have sum := h.sum
  unfold balanced at sum
  unfold X Y
  constructor
  · apply sub_eq_zero.mpr
    apply (sq_eq_sq₀ (mul_pos k_pos pb).le (add_pos pa pc).le).mp
    rw [mul_pow,kk]
    nlinarith only [sum,ha,hb,hc,diff]
  apply sub_eq_zero.mpr
  apply (sq_eq_sq₀ (sub_nonneg.mpr ac.le) (mul_pos k_pos pd).le).mp
  rw [mul_pow,kk]
  nlinarith only [sum,ha,hc,hd,diff]

end SquarePeg.CenterRays
end
