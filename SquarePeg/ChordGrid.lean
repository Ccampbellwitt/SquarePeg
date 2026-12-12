import SquarePeg.RoughReturn

namespace SquarePeg

/-- The endpoint disk bound is preserved when the grid is coarsened. -/
theorem chordGrid_active (d b last : ℝ)
    (hd : d ≤ (6/5)^2*last) (hb : last ≤ b) : d ≤ 1.44*b := by
  linarith

/-- Summable majorant for the normalized areas at the active levels. -/
theorem chordGrid_summable (j : ℝ) (hj : 0 < j) :
    1/(j+1)^2 ≤ 1/j - 1/(j+1) := by
  have hp : 0 < j+1 := by linarith
  have hq := mul_pos hj hp
  have h : 1/j - 1/(j+1) = 1/(j*(j+1)) := by
    apply (eq_div_iff hq.ne').2
    rw [sub_mul, ← mul_assoc, one_div_mul_cancel hj.ne', one_mul,
      mul_comm j, ← mul_assoc, one_div_mul_cancel hp.ne', one_mul]
    ring
  rw [h]
  exact one_div_le_one_div_of_le hq (by nlinarith)

/-- Grid charges total and weights over the first n cells. -/
def chordGridSum (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => chordGridSum f n + f n

theorem chordGrid_select (n : ℕ) (p c W V : ℝ) (H N A : ℕ → ℝ)
    (hp : 3 < p) (hc : 0 < c) (hv : 0 ≤ V)
    (ha : chordGridSum A n ≤ V)
    (hw : 1/2 + c*V/100 < W)
    (budget : 2*p*W ≤ p + chordGridSum (fun j => 4*H j + 3*p*N j) n) :
    ∃ j < n, c*A j/300 ≤ H j ∨ c*A j/300 ≤ N j := by
  by_contra h
  have bound : ∀ m ≤ n, chordGridSum (fun j => 4*H j + 3*p*N j) m ≤
      (4+3*p)*c/300 * chordGridSum A m := by
    intro m
    induction m with
    | zero => intro; simp [chordGridSum]
    | succ m ih =>
      intro hm
      have hH : H m < c*A m/300 := lt_of_not_ge (fun e => h ⟨m,hm,Or.inl e⟩)
      have hN : N m < c*A m/300 := lt_of_not_ge (fun e => h ⟨m,hm,Or.inr e⟩)
      rw [chordGridSum, chordGridSum, mul_add]
      exact add_le_add (ih (Nat.le_of_succ_le hm))
        (by linarith [mul_lt_mul_of_pos_left hN (by linarith : 0 < p)])
  have hsum := (bound n le_rfl).trans
    (mul_le_mul_of_nonneg_left ha (div_nonneg
      (mul_nonneg (by linarith) hc.le) (by norm_num)))
  have hmul := mul_le_mul_of_nonneg_right (by linarith : 4+3*p ≤ 6*p)
    (mul_nonneg hc.le hv)
  linarith only [budget, hsum, hmul, mul_lt_mul_of_pos_left hw (by linarith : 0 < p)]

/-- Normal displacement in the folded arm has positive derivative. -/
theorem fold_numerator (s b K : ℝ) (hs : 1 ≤ s) (hb : b ≤ 1.01)
    (hb' : 1 ≤ b) : 0 < 3*s-b+4*K^2*s^2*(s+b) := by
  have h := mul_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg s))
    (by linarith : 0 ≤ s+b)
  linarith

theorem fold_separation (d t M a : ℝ) (hd : 0 < d) (ht : 0 < t)
    (ha : M*|a| ≤ d*t/2) : 0 < d*t-M*|a| := by
  linarith [mul_pos hd ht]

/-- In the small-angle chart, the last coordinate is fixed by the
first three to linear order. -/
theorem peak_linear (T X Y : ℝ) :
    T-X = (T+Y)+(T-Y)-(T+X) := by ring

theorem peak_faces (a b c a' b' x y : ℝ)
    (ha : a-a' < c-a) (hb : b' < b) (hx : a' ≤ x) (hy : y ≤ b') :
    a+a-c-x < 0 ∧ 0 < b+b-b-y := by constructor <;> linarith

/-- Cost of a chain with s occupied bins and jumps at most 45 s³. -/
theorem spread_cost (s q : ℝ) (hs : 1 ≤ s) (hq : 0 ≤ q) :
    (s*(45*s^3)+1+40*s^3+4)*q ≤ 90*s^4*q := by
  have h₂ : 1 ≤ s^2 := by nlinarith
  have h₃ : 1 ≤ s^3 := by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg s : 0 ≤ s^2)]
  apply mul_le_mul_of_nonneg_right _ hq
  nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ s^3)]

theorem spread_gap (p r a b q : ℝ) (hd : 11*q ≤ r-p)
    (ha : |a-p| ≤ 4*q) (hb : |b-r| ≤ 4*q) :
    3*q ≤ b-a := by
  rw [abs_le] at ha hb
  linarith

/-- Cost of inserting a single point between two angular samples
whose profile values are a and b, with excursion height at most E. -/
theorem profile_split (a b x E : ℝ) (he : 0 ≤ E)
    (hlo : min a b - E ≤ x) (hhi : x ≤ max a b + E) :
    |a-x| + |x-b| ≤ |a-b| + 2*E := by
  rcases le_total a b with h|h
  · rw [min_eq_left h] at hlo
    rw [max_eq_right h] at hhi
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total a x with ha|ha <;> rcases le_total x b with hb|hb <;>
      simp only [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr ha),
        abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonpos (sub_nonpos.mpr hb)] <;> linarith
  · rw [min_eq_right h] at hlo
    rw [max_eq_left h] at hhi
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total a x with ha|ha <;> rcases le_total x b with hb|hb <;>
      simp only [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr ha),
        abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonpos (sub_nonpos.mpr hb)] <;> linarith

theorem depth_halving (x y z : ℝ) (h : y+z < x) :
    y < x/2 ∨ z < x/2 := by
  by_cases hy : y < x/2
  · exact Or.inl hy
  · exact Or.inr (by linarith)

theorem peak_quadratic (p β t err : ℝ)
    (hb : 0 ≤ β) (hu : β ≤ 0.2*p) (ht : p ≤ t) (ht' : t ≤ 1.2*p)
    (he : |err| ≤ p^2/4) :
    -2*p^2 ≤ β^2-t^2+err ∧ β^2-t^2+err ≤ -p^2/2 := by
  rw [abs_le] at he
  have h := mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 0.2*p+β)
  have h' := mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ t+p)
  have h'' := mul_nonneg (sub_nonneg.mpr ht') (by linarith : 0 ≤ 1.2*p+t)
  constructor <;> nlinarith [sq_nonneg β, sq_nonneg p]

end SquarePeg
