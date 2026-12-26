import SquarePeg.PolygonChart

/-!
# PL polygon curve data for the split-lobe design

Forty-ninth pass (December 25).  Collin chose "PL polygon
curve data for split-lobe".  Pass 41 left the split-lobe
`Reading` modulo the polygon curve data (continuity,
periodicity, period injectivity, marks, avoidance), which
were not formalized in Lean for the 21-segment `ℚ(√3)`
polygon of passes 29/41.  This pass formalizes the curve
itself and discharges every `reading_of_data` hypothesis,
giving the split-lobe `Reading` unconditionally.

Pass criteria, stated in advance.  Close: the PL
parametrization in Lean with continuity, periodicity,
strip injectivity, marks, avoidance, and `Reading`
unconditional via the winding algebra.  Kill: an exact
field fails, or the injectivity formalization obstruction
is quantified.  Conditional: the maximal subset
formalized, remaining exact segment checks named.

Method: finite exact certificates in `ℤ[√3]`.  Vertex
coordinates scaled by `20` are pairs of integer pairs
`VZ`; determinants and cross-product signs are computed
in `ℤ[√3]` (`detZ`, `imZ`, `reZ`, `rePolarZ`) and checked
by `decide` (kernel integer arithmetic; `native_decide`
is not used).  Reflection lemmas (`zsign_pos`,
`det2_eq_zeval_detZ`, `imCross_vertex`, `reCross_vertex`)
turn the integer signs into real sign facts.  Nonadjacent
segments are separated by a supporting line of one of
them (`sepCheck`); adjacent segments meet only at the
shared vertex (adjacent determinant nonzero); the
predictions avoid every segment's supporting line.  The
gap change is `-2π` by the single-crossing criterion of
pass 41 on the `r`--`c` arc; the far-arc change is `+2π`
by the same criterion on the reversed far arc; a change
split lemma gives full-period cross change `0`.

Scope reminder: split-lobe fails `NoExtra` (reversed
contact) and `T`-joining (pass 29), so no
`UnitPair + NoExtra` promotion follows, and `ChartData`
for this polygon remains unconstructed.  Route (2), C4,
and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.SplitLobe
open Set Real Mirror Encounter ChartBundle PolygonChart Topology
open scoped unitInterval ComplexConjugate

/-! ## Exact certificates in `ℤ[√3]` -/

/-- An element `a + b√3` of `ℤ[√3]`, as a pair of integers. -/
abbrev Z3 := ℤ × ℤ

def zadd (a b : Z3) : Z3 := (a.1 + b.1, a.2 + b.2)
def zsub (a b : Z3) : Z3 := (a.1 - b.1, a.2 - b.2)
def zmul (a b : Z3) : Z3 :=
  (a.1 * b.1 + 3 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Sign of `a + b√3`, computed in integers. -/
def zsign (q : Z3) : ℤ :=
  if 0 < q.1 ∧ 0 ≤ q.2 then 1
  else if q.1 < 0 ∧ q.2 ≤ 0 then -1
  else if q.1 = 0 ∧ q.2 = 0 then 0
  else if 3 * q.2 ^ 2 < q.1 ^ 2 then (if 0 < q.1 then 1 else -1)
  else if q.1 ^ 2 < 3 * q.2 ^ 2 then (if 0 < q.2 then 1 else -1)
  else 0

/-- Evaluation `a + b√3` in `ℝ`. -/
def zeval (q : Z3) : ℝ := q.1 + q.2 * Real.sqrt 3

theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

/-- Reflection: a positive integer sign gives a positive
real value. -/
theorem zsign_pos {q : Z3} (h : zsign q = 1) : 0 < zeval q := by
  unfold zsign at h
  unfold zeval
  by_cases h1 : 0 < q.1 ∧ 0 ≤ q.2
  · have ha : (0:ℝ) < q.1 := by exact_mod_cast h1.1
    have hb : (0:ℝ) ≤ q.2 * Real.sqrt 3 :=
      mul_nonneg (by exact_mod_cast h1.2) sqrt3_pos.le
    linarith
  rw [if_neg h1] at h
  by_cases h2 : q.1 < 0 ∧ q.2 ≤ 0
  · rw [if_pos h2] at h; omega
  rw [if_neg h2] at h
  by_cases h3 : q.1 = 0 ∧ q.2 = 0
  · rw [if_pos h3] at h; omega
  rw [if_neg h3] at h
  by_cases h4 : 3 * q.2 ^ 2 < q.1 ^ 2
  · rw [if_pos h4] at h
    by_cases h5 : 0 < q.1
    · have hsq : (q.2 * Real.sqrt 3) ^ 2 < (q.1 : ℝ) ^ 2 := by
        have h4' : (3:ℝ) * q.2 ^ 2 < q.1 ^ 2 := by exact_mod_cast h4
        nlinarith [sqrt3_sq]
      have habs := abs_lt_of_sq_lt_sq hsq
        (by exact_mod_cast h5.le : (0:ℝ) ≤ q.1)
      linarith [neg_abs_le (q.2 * Real.sqrt 3 : ℝ)]
    · rw [if_neg h5] at h; omega
  rw [if_neg h4] at h
  by_cases h6 : q.1 ^ 2 < 3 * q.2 ^ 2
  · rw [if_pos h6] at h
    by_cases h7 : 0 < q.2
    · have hsq : (q.1 : ℝ) ^ 2 < (q.2 * Real.sqrt 3) ^ 2 := by
        have h6' : (q.1 : ℝ) ^ 2 < 3 * q.2 ^ 2 := by exact_mod_cast h6
        nlinarith [sqrt3_sq]
      have hb : (0:ℝ) < q.2 * Real.sqrt 3 :=
        mul_pos (by exact_mod_cast h7) sqrt3_pos
      have habs := abs_lt_of_sq_lt_sq hsq hb.le
      linarith [neg_abs_le (q.1 : ℝ)]
    · rw [if_neg h7] at h; omega
  rw [if_neg h6] at h; omega

/-- Reflection: a negative integer sign gives a negative
real value. -/
theorem zsign_neg {q : Z3} (h : zsign q = -1) : zeval q < 0 := by
  unfold zsign at h
  unfold zeval
  by_cases h1 : 0 < q.1 ∧ 0 ≤ q.2
  · rw [if_pos h1] at h; omega
  rw [if_neg h1] at h
  by_cases h2 : q.1 < 0 ∧ q.2 ≤ 0
  · have ha : (q.1 : ℝ) < 0 := by exact_mod_cast h2.1
    have hb : q.2 * Real.sqrt 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2.2)
        sqrt3_pos.le
    linarith
  rw [if_neg h2] at h
  by_cases h3 : q.1 = 0 ∧ q.2 = 0
  · rw [if_pos h3] at h; omega
  rw [if_neg h3] at h
  by_cases h4 : 3 * q.2 ^ 2 < q.1 ^ 2
  · rw [if_pos h4] at h
    by_cases h5 : 0 < q.1
    · rw [if_pos h5] at h; omega
    · have ha : (q.1 : ℝ) < 0 := by
        have hne : q.1 ≠ 0 := by
          intro hq
          rw [hq] at h4
          simp at h4
          nlinarith [sq_nonneg q.2]
        have : q.1 < 0 := by omega
        exact_mod_cast this
      have hsq : (q.2 * Real.sqrt 3) ^ 2 < (q.1 : ℝ) ^ 2 := by
        have h4' : (3:ℝ) * q.2 ^ 2 < q.1 ^ 2 := by exact_mod_cast h4
        nlinarith [sqrt3_sq]
      have hsq' : (q.2 * Real.sqrt 3) ^ 2 < (-(q.1 : ℝ)) ^ 2 := by
        rwa [neg_sq]
      have habs := abs_lt_of_sq_lt_sq hsq' (by linarith : (0:ℝ) ≤ -q.1)
      linarith [le_abs_self (q.2 * Real.sqrt 3 : ℝ)]
  rw [if_neg h4] at h
  by_cases h6 : q.1 ^ 2 < 3 * q.2 ^ 2
  · rw [if_pos h6] at h
    by_cases h7 : 0 < q.2
    · rw [if_pos h7] at h; omega
    · have hb : q.2 * Real.sqrt 3 < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast (by omega : q.2 < 0))
          sqrt3_pos
      have hsq : (q.1 : ℝ) ^ 2 < (q.2 * Real.sqrt 3) ^ 2 := by
        have h6' : (q.1 : ℝ) ^ 2 < 3 * q.2 ^ 2 := by exact_mod_cast h6
        nlinarith [sqrt3_sq]
      have hsq' : (q.1 : ℝ) ^ 2 < (-(q.2 * Real.sqrt 3)) ^ 2 := by
        rwa [neg_sq]
      have habs := abs_lt_of_sq_lt_sq hsq' (by linarith :
        (0:ℝ) ≤ -(q.2 * Real.sqrt 3))
      linarith [le_abs_self (q.1 : ℝ)]
  rw [if_neg h6] at h; omega

theorem zsign_ne_zero {q : Z3} (h : zsign q ≠ 0) : zeval q ≠ 0 := by
  rcases eq_or_ne (zsign q) 1 with h1 | h1
  · exact ne_of_gt (zsign_pos h1)
  · have : zsign q = -1 := by
      unfold zsign at h h1 ⊢
      split_ifs at h h1 ⊢ <;> simp_all
    exact ne_of_lt (zsign_neg this)

/-- A point with coordinates in `ℤ[√3]`, scaled by `20`. -/
abbrev ZP := Z3 × Z3

def psub (a b : ZP) : ZP := (zsub a.1 b.1, zsub a.2 b.2)
def detZ (a b : ZP) : Z3 := zsub (zmul a.1 b.2) (zmul a.2 b.1)

/-- Real determinant of two plane vectors. -/
def det2 (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem det2_add_right (a b c : ℂ) :
    det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2]; ring

theorem det2_smul_right (a b : ℂ) (s : ℝ) :
    det2 a (s • b) = s * det2 a b := by
  simp [det2, Complex.real_smul]; ring

theorem det2_self (a : ℂ) : det2 a a = 0 := by simp [det2]; ring

theorem det2_neg_right (a b : ℂ) : det2 a (-b) = -det2 a b := by
  simp [det2]; ring

theorem det2_antisymm (a b : ℂ) : det2 a b = -det2 b a := by
  simp [det2]; ring

/-! ## The split-lobe polygon data -/

/-- Vertices scaled by `20`, in `ℤ[√3]` coordinates.
`VZ 21 = VZ 0` closes the polygon. -/
def VZ : ℕ → ZP
  | 0 => ((0, 0), (0, 0))
  | 1 => ((-5, 0), (0, 5))
  | 2 => ((20, 0), (0, 0))
  | 3 => ((0, 5), (5, 0))
  | 4 => ((10, 0), (0, 10))
  | 5 => ((11, 0), (23, 0))
  | 6 => ((-2, 0), (36, 0))
  | 7 => ((-17, 0), (24, 0))
  | 8 => ((0, 0), (20, 0))
  | 9 => ((0, -10), (10, 0))
  | 10 => ((-30, 0), (16, 0))
  | 11 => ((-30, 0), (-10, 0))
  | 12 => ((-14, 0), (-7, 0))
  | 13 => ((12, 0), (-16, 0))
  | 14 => ((32, 0), (-7, 0))
  | 15 => ((32, 0), (32, 0))
  | 16 => ((15, 0), (32, 0))
  | 17 => ((12, 0), (22, 0))
  | 18 => ((18, 0), (11, 0))
  | 19 => ((25, 0), (2, 0))
  | 20 => ((25, 0), (-9, 0))
  | 21 => ((0, 0), (0, 0))  | _ => ((0, 0), (0, 0))

/-- The vertex as a complex number. -/
def V (i : ℕ) : ℂ :=
  ⟨zeval (VZ i).1 / 20, zeval (VZ i).2 / 20⟩

/-- Vertex parameters; `τ 21 = 1`. -/
def τ : ℕ → ℝ
  | 0 => 0
  | 1 => 3/20
  | 2 => 3/10
  | 3 => 2/5
  | 4 => 1/2
  | 5 => 53/100
  | 6 => 14/25
  | 7 => 29/50
  | 8 => 3/5
  | 9 => 7/10
  | 10 => 37/50
  | 11 => 39/50
  | 12 => 41/50
  | 13 => 21/25
  | 14 => 43/50
  | 15 => 89/100
  | 16 => 23/25
  | 17 => 47/50
  | 18 => 24/25
  | 19 => 97/100
  | 20 => 49/50
  | 21 => 1  | _ => 1

/-- The mark `R = 1/2 + i√3/2`, vertex `4`. -/
def Rsl : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem V_four : V 4 = Rsl := by
  simp [V, VZ, zeval, Rsl]; constructor <;> ring
theorem V_eight : V 8 = Complex.I := by
  apply Complex.ext <;> simp [V, VZ, zeval]
theorem V_zero : V 0 = 0 := by
  apply Complex.ext <;> simp [V, VZ, zeval]
theorem V_twentyone : V 21 = 0 := by
  apply Complex.ext <;> simp [V, VZ, zeval]

theorem norm_Rsl : ‖Rsl‖ = 1 := by
  have h : ‖Rsl‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq, Rsl]
    nlinarith [sqrt3_sq]
  nlinarith [norm_nonneg Rsl]

theorem Rsl_ne_one : Rsl ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp [Rsl] at this

/-- Determinant reflection: the real determinant of vertex
differences is the evaluated integer determinant over
`400`. -/
theorem det2_vertex_sub (i j k : ℕ) :
    det2 (V j - V i) (V k - V i)
      = zeval (detZ (psub (VZ j) (VZ i)) (psub (VZ k) (VZ i))) / 400 := by
  simp only [det2, V, zeval, detZ, psub, zsub, zmul,
    Complex.sub_re, Complex.sub_im]
  push_cast
  ring_nf
  rw [sqrt3_sq]
  ring

/-- A scaled integer point as a complex number. -/
def point (p : ZP) : ℂ := ⟨zeval p.1 / 20, zeval p.2 / 20⟩

theorem V_eq_point (i : ℕ) : V i = point (VZ i) := rfl

/-- Determinant reflection for arbitrary scaled points. -/
theorem det2_point_sub (p q : ZP) (i j : ℕ) :
    det2 (point p - V i) (point q - V j)
      = zeval (detZ (psub p (VZ i)) (psub q (VZ j))) / 400 := by
  simp only [det2, V, point, zeval, detZ, psub, zsub, zmul,
    Complex.sub_re, Complex.sub_im]
  push_cast
  ring_nf
  rw [sqrt3_sq]
  ring

/-- Affine interpolation on segment `i`. -/
def seg (i : ℕ) (t : ℝ) : ℂ :=
  (1 - (t - τ i) / (τ (i + 1) - τ i)) • V i
    + ((t - τ i) / (τ (i + 1) - τ i)) • V (i + 1)

/-- The segment fraction. -/
def frac (i : ℕ) (t : ℝ) : ℝ := (t - τ i) / (τ (i + 1) - τ i)

theorem seg_eq_combo (i : ℕ) (t : ℝ) :
    seg i t = (1 - frac i t) • V i + frac i t • V (i + 1) := rfl

theorem τ_gap_pos {i : ℕ} (hi : i < 21) : 0 < τ (i + 1) - τ i := by
  interval_cases i <;> norm_num [τ]

theorem frac_mem_Icc {i : ℕ} (hi : i < 21) {t : ℝ}
    (ht : t ∈ Icc (τ i) (τ (i + 1))) : frac i t ∈ Icc (0:ℝ) 1 := by
  have hg := τ_gap_pos hi
  unfold frac
  constructor
  · exact div_nonneg (by linarith [ht.1]) hg.le
  · rw [div_le_one hg]; linarith [ht.2]

theorem seg_left {i : ℕ} (hi : i < 21) : seg i (τ i) = V i := by
  have hg := τ_gap_pos hi
  simp [seg, sub_self, zero_div]
theorem seg_right {i : ℕ} (hi : i < 21) :
    seg i (τ (i + 1)) = V (i + 1) := by
  have hg : τ (i + 1) - τ i ≠ 0 := ne_of_gt (τ_gap_pos hi)
  simp [seg, div_self hg]

theorem continuous_seg (i : ℕ) : Continuous (seg i) := by
  unfold seg
  fun_prop

/-- The PL curve on one period, by nested pieces. -/
def γ0 (t : ℝ) : ℂ :=
  if t < τ 1 then seg 0 t else
  if t < τ 2 then seg 1 t else
  if t < τ 3 then seg 2 t else
  if t < τ 4 then seg 3 t else
  if t < τ 5 then seg 4 t else
  if t < τ 6 then seg 5 t else
  if t < τ 7 then seg 6 t else
  if t < τ 8 then seg 7 t else
  if t < τ 9 then seg 8 t else
  if t < τ 10 then seg 9 t else
  if t < τ 11 then seg 10 t else
  if t < τ 12 then seg 11 t else
  if t < τ 13 then seg 12 t else
  if t < τ 14 then seg 13 t else
  if t < τ 15 then seg 14 t else
  if t < τ 16 then seg 15 t else
  if t < τ 17 then seg 16 t else
  if t < τ 18 then seg 17 t else
  if t < τ 19 then seg 18 t else
  if t < τ 20 then seg 19 t else
  seg 20 t

set_option maxHeartbeats 3200000 in
/-- `γ0` at a vertex parameter is the vertex. -/
theorem γ0_at_τ {i : ℕ} (hi : i ≤ 21) : γ0 (τ i) = V i := by
  interval_cases i
  · unfold γ0
    rw [if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_pos (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ])]
    exact seg_left (by norm_num)
  · unfold γ0
    rw [if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ]), if_neg (by norm_num [τ])]
    exact seg_right (by norm_num)

set_option maxHeartbeats 3200000 in
/-- Segment characterization of `γ0`. -/
theorem γ0_eq_seg {i : ℕ} (hi : i < 21) {t : ℝ}
    (ht : t ∈ Icc (τ i) (τ (i + 1))) : γ0 t = seg i t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h, seg_right hi]
    exact γ0_at_τ (by omega)
  interval_cases i
  · norm_num [τ] at ht
    unfold γ0
    rw [if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_pos h]
  · norm_num [τ] at ht
    unfold γ0
    rw [if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1]), if_neg (by norm_num [τ]; linarith [ht.1])]

theorem γ0_zero : γ0 0 = 0 := by
  have h := γ0_eq_seg (i := 0) (by norm_num)
    (t := 0) ⟨le_rfl, by norm_num [τ]⟩
  rw [h, show (0:ℝ) = τ 0 from rfl, seg_left (by norm_num), V_zero]

theorem γ0_one : γ0 1 = 0 := by
  have h := γ0_eq_seg (i := 20) (by norm_num)
    (t := 1) ⟨by norm_num [τ], by norm_num [τ]⟩
  rw [h, show (1:ℝ) = τ 21 from rfl, seg_right (by norm_num),
    V_twentyone]

/-- Continuity of `γ0` on `[0, 1]`, by pasting the pieces. -/
theorem continuousOn_γ0 : ContinuousOn γ0 (Icc 0 1) := by
  have hpiece : ∀ i : ℕ, i < 21 →
      ContinuousOn γ0 (Icc (τ i) (τ (i + 1))) := by
    intro i hi
    apply ContinuousOn.congr (continuous_seg i).continuousOn
    intro t ht
    exact γ0_eq_seg hi ht
  have hunion : (Icc (0:ℝ) 1)
      = ⋃ i ∈ Finset.range 21, Icc (τ i) (τ (i + 1)) := by
    ext t
    simp only [mem_Icc, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro ht
      -- locate the segment containing `t`
      by_cases h0 : t ≤ τ 1
      · exact ⟨0, by norm_num, by simpa [τ] using ht.1, h0⟩
      by_cases h1 : t ≤ τ 2
      · exact ⟨1, by norm_num, by linarith [h0], h1⟩
      by_cases h2 : t ≤ τ 3
      · exact ⟨2, by norm_num, by linarith [h1], h2⟩
      by_cases h3 : t ≤ τ 4
      · exact ⟨3, by norm_num, by linarith [h2], h3⟩
      by_cases h4 : t ≤ τ 5
      · exact ⟨4, by norm_num, by linarith [h3], h4⟩
      by_cases h5 : t ≤ τ 6
      · exact ⟨5, by norm_num, by linarith [h4], h5⟩
      by_cases h6 : t ≤ τ 7
      · exact ⟨6, by norm_num, by linarith [h5], h6⟩
      by_cases h7 : t ≤ τ 8
      · exact ⟨7, by norm_num, by linarith [h6], h7⟩
      by_cases h8 : t ≤ τ 9
      · exact ⟨8, by norm_num, by linarith [h7], h8⟩
      by_cases h9 : t ≤ τ 10
      · exact ⟨9, by norm_num, by linarith [h8], h9⟩
      by_cases h10 : t ≤ τ 11
      · exact ⟨10, by norm_num, by linarith [h9], h10⟩
      by_cases h11 : t ≤ τ 12
      · exact ⟨11, by norm_num, by linarith [h10], h11⟩
      by_cases h12 : t ≤ τ 13
      · exact ⟨12, by norm_num, by linarith [h11], h12⟩
      by_cases h13 : t ≤ τ 14
      · exact ⟨13, by norm_num, by linarith [h12], h13⟩
      by_cases h14 : t ≤ τ 15
      · exact ⟨14, by norm_num, by linarith [h13], h14⟩
      by_cases h15 : t ≤ τ 16
      · exact ⟨15, by norm_num, by linarith [h14], h15⟩
      by_cases h16 : t ≤ τ 17
      · exact ⟨16, by norm_num, by linarith [h15], h16⟩
      by_cases h17 : t ≤ τ 18
      · exact ⟨17, by norm_num, by linarith [h16], h17⟩
      by_cases h18 : t ≤ τ 19
      · exact ⟨18, by norm_num, by linarith [h17], h18⟩
      by_cases h19 : t ≤ τ 20
      · exact ⟨19, by norm_num, by linarith [h18], h19⟩
      · exact ⟨20, by norm_num, by linarith [h19],
          by simpa [τ] using ht.2⟩
    · rintro ⟨i, hi, ht1, ht2⟩
      have hτ0 : (0:ℝ) ≤ τ i := by
        interval_cases i <;> norm_num [τ]
      have hτ1 : τ (i + 1) ≤ 1 := by
        interval_cases i <;> norm_num [τ]
      exact ⟨le_trans hτ0 ht1, le_trans ht2 hτ1⟩
  rw [hunion]
  -- finite union of closed pieces, by induction on the range
  have hfin : ∀ n : ℕ, n ≤ 21 → ContinuousOn γ0
      (⋃ i ∈ Finset.range n, Icc (τ i) (τ (i + 1))) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_succ, Finset.set_biUnion_insert]
      apply ContinuousOn.union_of_isClosed
      · exact hpiece n (by omega)
      · exact ih (by omega)
      · exact isClosed_Icc
      · exact isClosed_biUnion_finset
          (fun i _ => isClosed_Icc)
  exact hfin 21 le_rfl

/-- The periodic PL curve, via the circle lift. -/
def γ (t : ℝ) : ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 γ0
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) t)

theorem γ_eq_coe (t : ℝ) :
    γ t = AddCircle.liftIco (1 : ℝ) 0 γ0 (t : AddCircle (1 : ℝ)) :=
  rfl

theorem γ_periodic : Function.Periodic γ 1 := by
  intro t
  have h1 : QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
      (1 : ℝ) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (by simp)
  unfold γ
  rw [map_add, h1, add_zero]

theorem continuous_γ : Continuous γ := by
  show Continuous ((AddCircle.liftIco (1 : ℝ) 0 γ0) ∘
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
  apply Continuous.comp _ (AddCircle.continuous_mk' (1 : ℝ))
  apply AddCircle.liftIco_zero_continuous
  · rw [γ0_zero, γ0_one]
  · exact continuousOn_γ0

theorem γ_eq_γ0_of_mem_Ico {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    γ t = γ0 t := by
  rw [γ_eq_coe, AddCircle.liftIco_zero_coe_apply ht]

theorem γ_eq_seg {i : ℕ} (hi : i < 21) {t : ℝ}
    (ht : t ∈ Icc (τ i) (τ (i + 1))) (ht1 : t < 1) :
    γ t = seg i t := by
  have ht0 : (0:ℝ) ≤ t := by
    have : (0:ℝ) ≤ τ i := by interval_cases i <;> norm_num [τ]
    linarith [ht.1]
  rw [γ_eq_γ0_of_mem_Ico ⟨ht0, ht1⟩, γ0_eq_seg hi ht]

theorem γ_half : γ (1 / 2) = Rsl := by
  have h := γ_eq_seg (i := 4) (by norm_num)
    (t := 1 / 2) ⟨by norm_num [τ], by norm_num [τ]⟩ (by norm_num)
  rw [h, show (1:ℝ) / 2 = τ 4 from rfl, seg_left (by norm_num), V_four]

theorem γ_three_fifths : γ (3 / 5) = Complex.I := by
  have h := γ_eq_seg (i := 8) (by norm_num)
    (t := 3 / 5) ⟨by norm_num [τ], by norm_num [τ]⟩ (by norm_num)
  rw [h, show (3:ℝ) / 5 = τ 8 from rfl, seg_left (by norm_num), V_eight]

/-! ## Injectivity and avoidance certificates -/

/-- Supporting-line separation check for nonadjacent
segment pairs, in integer arithmetic. -/
def sepOk (i j : ℕ) : Bool :=
  let s1 := zsign (detZ (psub (VZ (i + 1)) (VZ i)) (psub (VZ j) (VZ i)))
  let s2 := zsign (detZ (psub (VZ (i + 1)) (VZ i))
    (psub (VZ (j + 1)) (VZ i)))
  let s3 := zsign (detZ (psub (VZ (j + 1)) (VZ j)) (psub (VZ i) (VZ j)))
  let s4 := zsign (detZ (psub (VZ (j + 1)) (VZ j))
    (psub (VZ (i + 1)) (VZ j)))
  (s1 == 1 && s2 == 1) || (s1 == -1 && s2 == -1) ||
  (s3 == 1 && s4 == 1) || (s3 == -1 && s4 == -1)

def sepCheck : Bool :=
  (List.range 21).all fun i => (List.range 21).all fun j =>
    !(i + 1 < j) || (i == 0 && j == 20) || sepOk i j

theorem sepCheck_true : sepCheck = true := by decide

theorem sepOk_of {i j : ℕ} (hi : i < 21) (hj : j < 21)
    (hij : i + 1 < j) (hnot : ¬ (i = 0 ∧ j = 20)) :
    sepOk i j = true := by
  have h := sepCheck_true
  unfold sepCheck at h
  rw [List.all_eq_true] at h
  specialize h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h
  specialize h j (List.mem_range.mpr hj)
  simpa [hij, hnot] using h

/-- Adjacent determinant check. -/
def adjCheck : Bool :=
  (List.range 20).all fun i =>
    zsign (detZ (psub (VZ (i + 1)) (VZ i))
      (psub (VZ (i + 2)) (VZ (i + 1)))) != 0

theorem adjCheck_true : adjCheck = true := by decide

theorem adj_det_ne {i : ℕ} (hi : i < 20) :
    det2 (V (i + 1) - V i) (V (i + 2) - V (i + 1)) ≠ 0 := by
  have h := adjCheck_true
  unfold adjCheck at h
  rw [List.all_eq_true] at h
  specialize h i (List.mem_range.mpr hi)
  simp only [bne_iff_ne, ne_eq] at h
  have hdet : det2 (V (i + 1) - V i) (V (i + 2) - V (i + 1))
      = zeval (detZ (psub (VZ (i + 1)) (VZ i))
          (psub (VZ (i + 2)) (VZ (i + 1)))) / 400 := by
    have := det2_point_sub (VZ (i + 1)) (VZ (i + 2)) i (i + 1)
    rwa [V_eq_point, V_eq_point] at this
  rw [hdet]
  exact div_ne_zero (zsign_ne_zero h) (by norm_num)

theorem cyc_det_ne :
    det2 (V 21 - V 20) (V 1 - V 0) ≠ 0 := by
  have h : zsign (detZ (psub (VZ 21) (VZ 20))
      (psub (VZ 1) (VZ 0))) ≠ 0 := by decide
  have hdet : det2 (V 21 - V 20) (V 1 - V 0)
      = zeval (detZ (psub (VZ 21) (VZ 20))
          (psub (VZ 1) (VZ 0))) / 400 := by
    have := det2_point_sub (VZ 21) (VZ 1) 20 0
    rwa [V_eq_point, V_eq_point] at this
  rw [hdet]
  exact div_ne_zero (zsign_ne_zero h) (by norm_num)

/-- Endpoint distinctness check. -/
def endCheck : Bool :=
  (List.range 21).all fun i =>
    zsign (psub (VZ (i + 1)) (VZ i)).1 != 0 ||
    zsign (psub (VZ (i + 1)) (VZ i)).2 != 0

theorem endCheck_true : endCheck = true := by decide

theorem V_succ_ne {i : ℕ} (hi : i < 21) : V (i + 1) ≠ V i := by
  have h := endCheck_true
  unfold endCheck at h
  rw [List.all_eq_true] at h
  specialize h i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  intro heq
  rcases h with h | h
  · have hre : (V (i + 1) - V i).re
        = zeval (psub (VZ (i + 1)) (VZ i)).1 / 20 := by
      simp [V, zeval, psub, zsub]
      ring
    rw [heq] at hre
    simp at hre
    exact zsign_ne_zero h (by linarith [hre])
  · have him : (V (i + 1) - V i).im
        = zeval (psub (VZ (i + 1)) (VZ i)).2 / 20 := by
      simp [V, zeval, psub, zsub]
      ring
    rw [heq] at him
    simp at him
    exact zsign_ne_zero h (by linarith [him])

/-- The predictions as scaled integer points. -/
def PZ : ZP := ((20, 0), (20, 0))
def PRZ : ZP := ((10, -10), (10, 10))

theorem point_PZ : point PZ = P := by
  apply Complex.ext <;> simp [point, PZ, zeval, P]
theorem point_PRZ : point PRZ = P * Rsl := by
  apply Complex.ext <;>
    simp [point, PRZ, zeval, P, Rsl, Complex.mul_re, Complex.mul_im] <;>
    ring_nf

/-- Avoidance check: both predictions avoid every
segment's supporting line. -/
def avoidCheck : Bool :=
  (List.range 21).all fun i =>
    zsign (detZ (psub (VZ (i + 1)) (VZ i)) (psub PZ (VZ i))) != 0 &&
    zsign (detZ (psub (VZ (i + 1)) (VZ i)) (psub PRZ (VZ i))) != 0

theorem avoidCheck_true : avoidCheck = true := by decide

theorem avoid_det_ne {i : ℕ} (hi : i < 21) (p : ZP)
    (hp : p = PZ ∨ p = PRZ) :
    det2 (V (i + 1) - V i) (point p - V i) ≠ 0 := by
  have h := avoidCheck_true
  unfold avoidCheck at h
  rw [List.all_eq_true] at h
  specialize h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rw [V_eq_point, det2_point_sub]
  apply div_ne_zero _ (by norm_num)
  apply zsign_ne_zero
  rcases hp with rfl | rfl
  · exact h.1
  · exact h.2

/-! ### Segment point algebra -/

theorem seg_sub_left (i : ℕ) (t : ℝ) :
    seg i t - V i = frac i t • (V (i + 1) - V i) := by
  rw [seg_eq_combo]
  module

theorem seg_sub_right (i : ℕ) (t : ℝ) :
    seg i t - V (i + 1) = -(1 - frac i t) • (V (i + 1) - V i) := by
  rw [seg_eq_combo]
  module

theorem det2_seg_sub_left (i : ℕ) (t : ℝ) :
    det2 (V (i + 1) - V i) (seg i t - V i) = 0 := by
  rw [seg_sub_left, det2_smul_right, det2_self, mul_zero]

theorem pos_combo {a b f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : f ∈ Icc (0:ℝ) 1) : 0 < (1 - f) * a + f * b := by
  rcases eq_or_lt_of_le hf.1 with rfl | hf0
  · simpa using ha
  rcases eq_or_lt_of_le hf.2 with h1 | hf1
  · subst h1; simpa using hb
  exact add_pos (mul_pos (by linarith) ha) (mul_pos hf0 hb)

theorem neg_combo {a b f : ℝ} (ha : a < 0) (hb : b < 0)
    (hf : f ∈ Icc (0:ℝ) 1) : (1 - f) * a + f * b < 0 := by
  have := pos_combo (a := -a) (b := -b) (by linarith) (by linarith) hf
  linarith

/-- Supporting-line separation: a point of segment `c--d`
cannot lie on segment `a--b` when `c, d` are strictly on
one side of the line through `a, b`. -/
theorem combo_ne_combo_of_det_pos {a b c d : ℂ} {s t : ℝ}
    (_hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h1 : 0 < det2 (b - a) (c - a))
    (h2 : 0 < det2 (b - a) (d - a)) :
    (1 - s) • a + s • b ≠ (1 - t) • c + t • d := by
  intro h
  have hdet : det2 (b - a) (((1 - t) • c + t • d) - a)
      = (1 - t) * det2 (b - a) (c - a)
        + t * det2 (b - a) (d - a) := by
    have e : ((1 - t) • c + t • d) - a
        = (1 - t) • (c - a) + t • (d - a) := by module
    rw [e, det2_add_right, det2_smul_right, det2_smul_right]
  have hpos := pos_combo h1 h2 ht
  rw [← hdet, ← h] at hpos
  have e : ((1 - s) • a + s • b) - a = s • (b - a) := by module
  rw [e, det2_smul_right, det2_self, mul_zero] at hpos
  exact lt_irrefl 0 hpos

theorem combo_ne_combo_of_det_neg {a b c d : ℂ} {s t : ℝ}
    (_hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h1 : det2 (b - a) (c - a) < 0)
    (h2 : det2 (b - a) (d - a) < 0) :
    (1 - s) • a + s • b ≠ (1 - t) • c + t • d := by
  intro h
  have hdet : det2 (b - a) (((1 - t) • c + t • d) - a)
      = (1 - t) * det2 (b - a) (c - a)
        + t * det2 (b - a) (d - a) := by
    have e : ((1 - t) • c + t • d) - a
        = (1 - t) • (c - a) + t • (d - a) := by module
    rw [e, det2_add_right, det2_smul_right, det2_smul_right]
  have hneg := neg_combo h1 h2 ht
  rw [← hdet, ← h] at hneg
  have e : ((1 - s) • a + s • b) - a = s • (b - a) := by module
  rw [e, det2_smul_right, det2_self, mul_zero] at hneg
  exact lt_irrefl 0 hneg

/-- Nonadjacent segments are disjoint. -/
theorem seg_ne_seg_of_sep {i j : ℕ} (hi : i < 21) (hj : j < 21)
    (hij : i + 1 < j) (hnot : ¬ (i = 0 ∧ j = 20))
    {u v : ℝ} (hu : u ∈ Icc (τ i) (τ (i + 1)))
    (hv : v ∈ Icc (τ j) (τ (j + 1))) :
    seg i u ≠ seg j v := by
  have hsep := sepOk_of hi hj hij hnot
  unfold sepOk at hsep
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hsep
  have hfu := frac_mem_Icc hi hu
  have hfv := frac_mem_Icc hj hv
  have det_pos : ∀ {k : ℕ}, zsign (detZ (psub (VZ (i + 1)) (VZ i))
        (psub (VZ k) (VZ i))) = 1 →
      0 < det2 (V (i + 1) - V i) (V k - V i) := by
    intro k hk
    rw [det2_vertex_sub]
    exact div_pos (zsign_pos hk) (by norm_num)
  have det_neg : ∀ {k : ℕ}, zsign (detZ (psub (VZ (i + 1)) (VZ i))
        (psub (VZ k) (VZ i))) = -1 →
      det2 (V (i + 1) - V i) (V k - V i) < 0 := by
    intro k hk
    rw [det2_vertex_sub]
    exact div_neg_of_neg_of_pos (zsign_neg hk) (by norm_num)
  have det_pos' : ∀ {k : ℕ}, zsign (detZ (psub (VZ (j + 1)) (VZ j))
        (psub (VZ k) (VZ j))) = 1 →
      0 < det2 (V (j + 1) - V j) (V k - V j) := by
    intro k hk
    rw [det2_vertex_sub]
    exact div_pos (zsign_pos hk) (by norm_num)
  have det_neg' : ∀ {k : ℕ}, zsign (detZ (psub (VZ (j + 1)) (VZ j))
        (psub (VZ k) (VZ j))) = -1 →
      det2 (V (j + 1) - V j) (V k - V j) < 0 := by
    intro k hk
    rw [det2_vertex_sub]
    exact div_neg_of_neg_of_pos (zsign_neg hk) (by norm_num)
  rw [seg_eq_combo, seg_eq_combo]
  have hsep' :
      (((zsign (detZ (psub (VZ (i + 1)) (VZ i)) (psub (VZ j) (VZ i))) = 1 ∧
        zsign (detZ (psub (VZ (i + 1)) (VZ i))
          (psub (VZ (j + 1)) (VZ i))) = 1) ∨
       (zsign (detZ (psub (VZ (i + 1)) (VZ i)) (psub (VZ j) (VZ i))) = -1 ∧
        zsign (detZ (psub (VZ (i + 1)) (VZ i))
          (psub (VZ (j + 1)) (VZ i))) = -1)) ∨
       (zsign (detZ (psub (VZ (j + 1)) (VZ j)) (psub (VZ i) (VZ j))) = 1 ∧
        zsign (detZ (psub (VZ (j + 1)) (VZ j))
          (psub (VZ (i + 1)) (VZ j))) = 1)) ∨
      (zsign (detZ (psub (VZ (j + 1)) (VZ j)) (psub (VZ i) (VZ j))) = -1 ∧
       zsign (detZ (psub (VZ (j + 1)) (VZ j))
         (psub (VZ (i + 1)) (VZ j))) = -1) := by
    simpa [Bool.or_eq_true, Bool.and_eq_true] using hsep
  rcases hsep' with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact combo_ne_combo_of_det_pos hfu hfv (det_pos h1) (det_pos h2)
  · exact combo_ne_combo_of_det_neg hfu hfv (det_neg h1) (det_neg h2)
  · exact Ne.symm (combo_ne_combo_of_det_pos hfv hfu
      (det_pos' h1) (det_pos' h2))
  · exact Ne.symm (combo_ne_combo_of_det_neg hfv hfu
      (det_neg' h1) (det_neg' h2))

/-- Same-segment injectivity. -/
theorem seg_inj {i : ℕ} (hi : i < 21) {u v : ℝ}
    (_hu : u ∈ Icc (τ i) (τ (i + 1)))
    (_hv : v ∈ Icc (τ i) (τ (i + 1)))
    (h : seg i u = seg i v) : u = v := by
  have hfrac : frac i u = frac i v := by
    by_contra hne
    have hsub : seg i u - seg i v
        = (frac i u - frac i v) • (V (i + 1) - V i) := by
      rw [seg_eq_combo, seg_eq_combo]
      module
    rw [h, sub_self] at hsub
    rcases smul_eq_zero.mp hsub.symm with h1 | h1
    · exact hne (sub_eq_zero.mp h1)
    · exact V_succ_ne hi (sub_eq_zero.mp h1)
  unfold frac at hfrac
  have hg : τ (i + 1) - τ i ≠ 0 := ne_of_gt (τ_gap_pos hi)
  field_simp at hfrac
  linarith

/-- Adjacent segments meet only at the shared vertex. -/
theorem seg_adj_eq {i : ℕ} (hi : i < 20) {u v : ℝ}
    (_hu : u ∈ Icc (τ i) (τ (i + 1)))
    (_hv : v ∈ Icc (τ (i + 1)) (τ (i + 1 + 1)))
    (h : seg i u = seg (i + 1) v) :
    u = τ (i + 1) ∧ v = τ (i + 1) := by
  have hdet := adj_det_ne hi
  have hfrac_u : frac i u = 1 := by
    by_contra hne
    have e1 : det2 (V (i + 1 + 1) - V (i + 1))
        (seg i u - V (i + 1))
        = (1 - frac i u)
          * det2 (V (i + 1) - V i) (V (i + 1 + 1) - V (i + 1)) := by
      rw [seg_sub_right, det2_smul_right, det2_antisymm]
      ring
    have e2 : det2 (V (i + 1 + 1) - V (i + 1))
        (seg (i + 1) v - V (i + 1)) = 0 :=
      det2_seg_sub_left (i + 1) v
    rw [h] at e1
    rw [e2] at e1
    rcases mul_eq_zero.mp e1.symm with h1 | h1
    · exact hne (by linarith [sub_eq_zero.mp h1])
    · exact hdet h1
  have hfrac_v : frac (i + 1) v = 0 := by
    by_contra hne
    have e1 : det2 (V (i + 1) - V i)
        (seg (i + 1) v - V (i + 1))
        = frac (i + 1) v
          * det2 (V (i + 1) - V i) (V (i + 1 + 1) - V (i + 1)) := by
      rw [seg_sub_left, det2_smul_right]
    have e2 : det2 (V (i + 1) - V i) (seg i u - V (i + 1)) = 0 := by
      rw [seg_sub_right, det2_smul_right, det2_self, mul_zero]
    rw [← h] at e1
    rw [e2] at e1
    rcases mul_eq_zero.mp e1.symm with h1 | h1
    · exact hne h1
    · exact hdet h1
  constructor
  · unfold frac at hfrac_u
    have hg : τ (i + 1) - τ i ≠ 0 :=
      ne_of_gt (τ_gap_pos (by omega))
    field_simp at hfrac_u
    linarith
  · unfold frac at hfrac_v
    have hg : τ (i + 1 + 1) - τ (i + 1) ≠ 0 :=
      ne_of_gt (τ_gap_pos (by omega))
    have : v - τ (i + 1) = 0 :=
      (div_eq_zero_iff).mp hfrac_v |>.resolve_right hg
    linarith

/-- The wrap-around adjacent pair: segment `20` and
segment `0` meet only at the origin. -/
theorem seg_cyc_eq {u v : ℝ}
    (_hu : u ∈ Icc (τ 0) (τ 1))
    (_hv : v ∈ Icc (τ 20) (τ 21))
    (h : seg 20 v = seg 0 u) : v = 1 ∧ u = 0 := by
  have hdet := cyc_det_ne
  have hfrac_v : frac 20 v = 1 := by
    by_contra hne
    have e1 : det2 (V 1 - V 0) (seg 20 v - V 21)
        = (1 - frac 20 v) * det2 (V 21 - V 20) (V 1 - V 0) := by
      rw [seg_sub_right, det2_smul_right, det2_antisymm]
      ring
    have e2 : det2 (V 1 - V 0) (seg 0 u - V 21) = 0 := by
      rw [V_twentyone, ← V_zero]
      exact det2_seg_sub_left 0 u
    rw [h] at e1
    rw [e2] at e1
    rcases mul_eq_zero.mp e1.symm with h1 | h1
    · exact hne (by linarith [sub_eq_zero.mp h1])
    · exact hdet h1
  have hfrac_u : frac 0 u = 0 := by
    by_contra hne
    have e1 : det2 (V 21 - V 20) (seg 0 u - V 0)
        = frac 0 u * det2 (V 21 - V 20) (V 1 - V 0) := by
      rw [seg_sub_left, det2_smul_right]
    have e2 : det2 (V 21 - V 20) (seg 20 v - V 0) = 0 := by
      rw [V_zero, ← V_twentyone, seg_sub_right, det2_smul_right,
        det2_self, mul_zero]
    rw [← h] at e1
    rw [e2] at e1
    rcases mul_eq_zero.mp e1.symm with h1 | h1
    · exact hne h1
    · exact hdet h1
  constructor
  · unfold frac at hfrac_v
    norm_num [τ] at hfrac_v
    linarith
  · unfold frac at hfrac_u
    norm_num [τ] at hfrac_u
    linarith

/-- Every parameter in `[0, 1)` lies in some segment. -/
theorem exists_seg_index {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ i : ℕ, i < 21 ∧ t ∈ Icc (τ i) (τ (i + 1)) := by
  by_cases h0 : t ≤ τ 1
  · exact ⟨0, by norm_num, by simpa [τ] using ht.1, h0⟩
  by_cases h1 : t ≤ τ 2
  · exact ⟨1, by norm_num, by linarith [h0], h1⟩
  by_cases h2 : t ≤ τ 3
  · exact ⟨2, by norm_num, by linarith [h1], h2⟩
  by_cases h3 : t ≤ τ 4
  · exact ⟨3, by norm_num, by linarith [h2], h3⟩
  by_cases h4 : t ≤ τ 5
  · exact ⟨4, by norm_num, by linarith [h3], h4⟩
  by_cases h5 : t ≤ τ 6
  · exact ⟨5, by norm_num, by linarith [h4], h5⟩
  by_cases h6 : t ≤ τ 7
  · exact ⟨6, by norm_num, by linarith [h5], h6⟩
  by_cases h7 : t ≤ τ 8
  · exact ⟨7, by norm_num, by linarith [h6], h7⟩
  by_cases h8 : t ≤ τ 9
  · exact ⟨8, by norm_num, by linarith [h7], h8⟩
  by_cases h9 : t ≤ τ 10
  · exact ⟨9, by norm_num, by linarith [h8], h9⟩
  by_cases h10 : t ≤ τ 11
  · exact ⟨10, by norm_num, by linarith [h9], h10⟩
  by_cases h11 : t ≤ τ 12
  · exact ⟨11, by norm_num, by linarith [h10], h11⟩
  by_cases h12 : t ≤ τ 13
  · exact ⟨12, by norm_num, by linarith [h11], h12⟩
  by_cases h13 : t ≤ τ 14
  · exact ⟨13, by norm_num, by linarith [h12], h13⟩
  by_cases h14 : t ≤ τ 15
  · exact ⟨14, by norm_num, by linarith [h13], h14⟩
  by_cases h15 : t ≤ τ 16
  · exact ⟨15, by norm_num, by linarith [h14], h15⟩
  by_cases h16 : t ≤ τ 17
  · exact ⟨16, by norm_num, by linarith [h15], h16⟩
  by_cases h17 : t ≤ τ 18
  · exact ⟨17, by norm_num, by linarith [h16], h17⟩
  by_cases h18 : t ≤ τ 19
  · exact ⟨18, by norm_num, by linarith [h17], h18⟩
  by_cases h19 : t ≤ τ 20
  · exact ⟨19, by norm_num, by linarith [h18], h19⟩
  · exact ⟨20, by norm_num, by linarith [h19],
      by simpa [τ] using ht.2.le⟩

/-- `γ0` is injective on `[0, 1)`. -/
theorem γ0_injOn : Set.InjOn γ0 (Ico (0:ℝ) 1) := by
  intro u hu v hv hγ
  obtain ⟨i, hi, hui⟩ := exists_seg_index hu
  obtain ⟨j, hj, hvj⟩ := exists_seg_index hv
  rw [γ0_eq_seg hi hui, γ0_eq_seg hj hvj] at hγ
  rcases lt_trichotomy i j with hlt | heq | hgt
  · by_cases hadj : j = i + 1
    · subst hadj
      exact (seg_adj_eq (by omega) hui hvj hγ).1.trans
        (seg_adj_eq (by omega) hui hvj hγ).2.symm
    by_cases hcyc : i = 0 ∧ j = 20
    · obtain ⟨rfl, rfl⟩ := hcyc
      have := (seg_cyc_eq hui hvj hγ.symm).1
      linarith [hv.2]
    · exact absurd hγ (seg_ne_seg_of_sep hi hj (by omega) hcyc hui hvj)
  · subst heq
    exact seg_inj hi hui hvj hγ
  · by_cases hadj : i = j + 1
    · subst hadj
      exact (seg_adj_eq (by omega) hvj hui hγ.symm).2.trans
        (seg_adj_eq (by omega) hvj hui hγ.symm).1.symm
    by_cases hcyc : j = 0 ∧ i = 20
    · obtain ⟨rfl, rfl⟩ := hcyc
      have := (seg_cyc_eq hvj hui hγ).1
      linarith [hu.2]
    · exact absurd hγ.symm
        (seg_ne_seg_of_sep hj hi (by omega) hcyc hvj hui)

/-- Integer shifts of the periodic curve. -/
theorem γ_sub_int (t : ℝ) (n : ℤ) : γ (t - n) = γ t := by
  have hper := γ_periodic.int_mul (-n)
  have h := hper t
  simpa [sub_eq_add_neg] using h

/-- Strip injectivity of the periodic curve. -/
theorem γ_inj {u v : ℝ} (hlt : u < v) (hlt1 : v < u + 1) :
    γ u ≠ γ v := by
  intro h
  set n : ℤ := ⌊u⌋ with hn
  set u' : ℝ := u - n with hu'
  set v' : ℝ := v - n with hv'
  have hu'mem : u' ∈ Ico (0:ℝ) 1 := by
    constructor
    · have h := Int.floor_le u
      simp only [hu', hn]
      linarith
    · have h := Int.lt_floor_add_one u
      simp only [hu', hn]
      linarith
  have hγu : γ u = γ u' := (γ_sub_int u n).symm
  have hγv : γ v = γ v' := (γ_sub_int v n).symm
  rw [hγu, hγv] at h
  have hlt' : u' < v' := by simp [hu', hv']; linarith
  have hlt1' : v' < u' + 1 := by simp [hu', hv']; linarith
  by_cases hv1 : v' < 1
  · have hv'mem : v' ∈ Ico (0:ℝ) 1 :=
      ⟨by linarith [hu'mem.1], hv1⟩
    rw [γ_eq_γ0_of_mem_Ico hu'mem, γ_eq_γ0_of_mem_Ico hv'mem] at h
    have := γ0_injOn hu'mem hv'mem h
    linarith
  · push_neg at hv1
    have hvmem : v' - 1 ∈ Ico (0:ℝ) 1 :=
      ⟨by linarith, by linarith [hu'mem.2]⟩
    have hγv1 : γ v' = γ (v' - 1) := by
      have := γ_periodic (v' - 1)
      rwa [sub_add_cancel] at this
    rw [hγv1, γ_eq_γ0_of_mem_Ico hu'mem,
      γ_eq_γ0_of_mem_Ico hvmem] at h
    have := γ0_injOn hu'mem hvmem h
    linarith

/-- The predictions avoid the curve. -/
theorem γ_avoid (t : ℝ) : γ t ≠ P ∧ γ t ≠ P * Rsl := by
  have hshift : γ t = γ (t - ⌊t⌋) := (γ_sub_int t ⌊t⌋).symm
  set t' : ℝ := t - ⌊t⌋ with ht'
  have ht'mem : t' ∈ Ico (0:ℝ) 1 := by
    constructor
    · have h := Int.floor_le t
      simp only [ht']
      linarith
    · have h := Int.lt_floor_add_one t
      simp only [ht']
      linarith
  obtain ⟨i, hi, hti⟩ := exists_seg_index ht'mem
  have hγt : γ t = seg i t' := by
    rw [hshift, γ_eq_γ0_of_mem_Ico ht'mem, γ0_eq_seg hi hti]
  constructor
  · intro h
    rw [hγt, ← point_PZ] at h
    have hdet := avoid_det_ne hi PZ (Or.inl rfl)
    apply hdet
    rw [← h]
    exact det2_seg_sub_left i t'
  · intro h
    rw [hγt, ← point_PRZ] at h
    have hdet := avoid_det_ne hi PRZ (Or.inr rfl)
    apply hdet
    rw [← h]
    exact det2_seg_sub_left i t'


/-! ## Cross-product sign certificates -/

/-- Imaginary part of the cross product at a scaled point,
times `40`, in `ℤ[√3]`. -/
def imZ (p : ZP) : Z3 :=
  (-p.1.1 + 3 * p.1.2 + p.2.1 + 3 * p.2.2,
   p.1.1 - p.1.2 + p.2.1 + p.2.2 - 40)

/-- Real part of the cross product at a scaled point,
times `400`, in `ℤ[√3]`. -/
def reZ (p : ZP) : Z3 :=
  zadd (zmul (zsub p.1 (20, 0)) (zsub p.1 (10, -10)))
    (zmul (zsub p.2 (20, 0)) (zsub p.2 (10, 10)))

/-- Polar form of the real part, times `400`. -/
def rePolarZ (p q : ZP) : Z3 :=
  zadd (zsub (zsub (zmul p.1 q.1)
      (zmul (15, -5) (zadd p.1 q.1))) (0, 0))
    (zsub (zmul p.2 q.2) (zmul (15, 5) (zadd p.2 q.2)))
  -- constant terms `400α + 400β = 400` are added below via
  -- the definition of `resultantZ` normalization; see
  -- `rePolar_vertex` for the exact identity used.

/-- Resultant of the affine imaginary part and quadratic
real part on segment `i`: its sign is the sign of the real
part at the imaginary zero. -/
def resultantZ (i : ℕ) : Z3 :=
  let L0 := imZ (VZ i)
  let L1 := imZ (VZ (i + 1))
  let Q0 := reZ (VZ i)
  let Q1 := reZ (VZ (i + 1))
  let Q01 := zadd (rePolarZ (VZ i) (VZ (i + 1))) (400, 0)
  zsub (zadd (zmul (zmul L1 L1) Q0) (zmul (zmul L0 L0) Q1))
    (zmul (2, 0) (zmul (zmul L0 L1) Q01))

theorem zeval_zadd (a b : Z3) :
    zeval (zadd a b) = zeval a + zeval b := by
  simp [zeval, zadd]; ring
theorem zeval_zsub (a b : Z3) :
    zeval (zsub a b) = zeval a - zeval b := by
  simp [zeval, zsub]; ring
theorem zeval_zmul (a b : Z3) :
    zeval (zmul a b) = zeval a * zeval b := by
  simp [zeval, zmul]
  linear_combination (-(a.2 * b.2) : ℝ) * sqrt3_sq

theorem imCross_vertex (i : ℕ) :
    (cross P (P * Rsl) (V i)).im = zeval (imZ (VZ i)) / 40 := by
  simp [cross, P, Rsl, V, zeval, imZ, Complex.mul_im, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring_nf
  rw [sqrt3_sq]
  ring

theorem reCross_vertex (i : ℕ) :
    (cross P (P * Rsl) (V i)).re = zeval (reZ (VZ i)) / 400 := by
  simp [cross, P, Rsl, V, zeval, reZ, zadd, zsub, zmul,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring_nf
  rw [sqrt3_sq]
  ring

/-- Polar form of the real part of the cross product. -/
def rePolar (a b : ℂ) : ℝ :=
  a.re * b.re - (1 + (1 - Real.sqrt 3) / 2) * (a.re + b.re) / 2
    + (1 - Real.sqrt 3) / 2
    + a.im * b.im - (1 + (1 + Real.sqrt 3) / 2) * (a.im + b.im) / 2
    + (1 + Real.sqrt 3) / 2

theorem rePolar_vertex (i j : ℕ) :
    rePolar (V i) (V j)
      = zeval (zadd (rePolarZ (VZ i) (VZ j)) (400, 0)) / 400 := by
  simp [rePolar, V, zeval, rePolarZ, zadd, zsub, zmul]
  ring_nf
  rw [sqrt3_sq]
  ring

/-- The imaginary part of the cross product is affine. -/
theorem imCross_combo (a b : ℂ) (f : ℝ) :
    (cross P (P * Rsl) ((1 - f) • a + f • b)).im
      = (1 - f) * (cross P (P * Rsl) a).im
        + f * (cross P (P * Rsl) b).im := by
  simp [cross, P, Rsl, Complex.mul_im, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.real_smul]
  ring

/-- The real part of the cross product is quadratic, with
the polar form as cross term. -/
theorem reCross_combo (a b : ℂ) (f : ℝ) :
    (cross P (P * Rsl) ((1 - f) • a + f • b)).re
      = (1 - f) ^ 2 * (cross P (P * Rsl) a).re
        + 2 * f * (1 - f) * rePolar a b
        + f ^ 2 * (cross P (P * Rsl) b).re := by
  simp [cross, P, Rsl, rePolar, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.real_smul]
  ring_nf

theorem imCross_seg (i : ℕ) (t : ℝ) :
    (cross P (P * Rsl) (seg i t)).im
      = (1 - frac i t) * (cross P (P * Rsl) (V i)).im
        + frac i t * (cross P (P * Rsl) (V (i + 1))).im := by
  rw [seg_eq_combo, imCross_combo]

theorem reCross_seg (i : ℕ) (t : ℝ) :
    (cross P (P * Rsl) (seg i t)).re
      = (1 - frac i t) ^ 2 * (cross P (P * Rsl) (V i)).re
        + 2 * frac i t * (1 - frac i t) * rePolar (V i) (V (i + 1))
        + frac i t ^ 2 * (cross P (P * Rsl) (V (i + 1))).re := by
  rw [seg_eq_combo, reCross_combo]

theorem imCross_seg_pos_of_zsign {i : ℕ} (hi : i < 21) {t : ℝ}
    (ht : t ∈ Icc (τ i) (τ (i + 1)))
    (h1 : zsign (imZ (VZ i)) = 1)
    (h2 : zsign (imZ (VZ (i + 1))) = 1) :
    0 < (cross P (P * Rsl) (seg i t)).im := by
  rw [imCross_seg, imCross_vertex, imCross_vertex]
  exact pos_combo (div_pos (zsign_pos h1) (by norm_num))
    (div_pos (zsign_pos h2) (by norm_num)) (frac_mem_Icc hi ht)

theorem imCross_seg_neg_of_zsign {i : ℕ} (hi : i < 21) {t : ℝ}
    (ht : t ∈ Icc (τ i) (τ (i + 1)))
    (h1 : zsign (imZ (VZ i)) = -1)
    (h2 : zsign (imZ (VZ (i + 1))) = -1) :
    (cross P (P * Rsl) (seg i t)).im < 0 := by
  rw [imCross_seg, imCross_vertex, imCross_vertex]
  exact neg_combo (div_neg_of_neg_of_pos (zsign_neg h1) (by norm_num))
    (div_neg_of_neg_of_pos (zsign_neg h2) (by norm_num))
    (frac_mem_Icc hi ht)

/-- Resultant reflection: the evaluated resultant is a
positive multiple of `L1²Q0 - 2L0L1Q01 + L0²Q1`. -/
theorem zeval_resultantZ (i : ℕ) :
    zeval (resultantZ i)
      = 640000 * ((cross P (P * Rsl) (V (i + 1))).im ^ 2
          * (cross P (P * Rsl) (V i)).re
        - 2 * (cross P (P * Rsl) (V i)).im
          * (cross P (P * Rsl) (V (i + 1))).im
          * rePolar (V i) (V (i + 1))
        + (cross P (P * Rsl) (V i)).im ^ 2
          * (cross P (P * Rsl) (V (i + 1))).re) := by
  unfold resultantZ
  simp only [zeval_zsub, zeval_zadd, zeval_zmul]
  rw [imCross_vertex (i + 1), imCross_vertex i, reCross_vertex i,
    reCross_vertex (i + 1), rePolar_vertex i (i + 1)]
  simp [zeval, zadd]
  ring

/-- Sign of the real part at an imaginary zero on a
segment, from the resultant sign. -/
theorem reCross_pos_of_imCross_eq_zero {i : ℕ} {t : ℝ}
    (him : (cross P (P * Rsl) (seg i t)).im = 0)
    (hres : zsign (resultantZ i) = 1) :
    0 < (cross P (P * Rsl) (seg i t)).re := by
  set L0 := (cross P (P * Rsl) (V i)).im with hL0
  set L1 := (cross P (P * Rsl) (V (i + 1))).im with hL1
  set Q0 := (cross P (P * Rsl) (V i)).re with hQ0
  set Q1 := (cross P (P * Rsl) (V (i + 1))).re with hQ1
  set Q01 := rePolar (V i) (V (i + 1)) with hQ01
  set f := frac i t with hf
  have hL : (1 - f) * L0 + f * L1 = 0 := by
    rw [← imCross_seg]; exact him
  have hexpr : 0 < L1 ^ 2 * Q0 - 2 * L0 * L1 * Q01 + L0 ^ 2 * Q1 := by
    have h := zsign_pos hres
    rw [zeval_resultantZ] at h
    nlinarith
  by_cases hLL : L0 = L1
  · rw [hLL] at hL
    have : L1 = 0 := by linarith
    have e : L1 ^ 2 * Q0 - 2 * L0 * L1 * Q01 + L0 ^ 2 * Q1 = 0 := by
      rw [hLL, this]; norm_num
    rw [e] at hexpr
    exact (lt_irrefl 0 hexpr).elim
  · have hne : L0 - L1 ≠ 0 := sub_ne_zero.mpr hLL
    have hf_eq : f = L0 / (L0 - L1) := by
      rw [eq_div_iff hne]
      linarith [hL]
    rw [reCross_seg, ← hf, hf_eq, ← hQ0, ← hQ1, ← hQ01]
    have hden : (0:ℝ) < (L0 - L1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hLL)
    have e : (1 - L0 / (L0 - L1)) ^ 2 * Q0
        + 2 * (L0 / (L0 - L1)) * (1 - L0 / (L0 - L1)) * Q01
        + (L0 / (L0 - L1)) ^ 2 * Q1
        = (L1 ^ 2 * Q0 - 2 * L0 * L1 * Q01 + L0 ^ 2 * Q1)
          / (L0 - L1) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact div_pos hexpr hden

theorem reCross_neg_of_imCross_eq_zero {i : ℕ} {t : ℝ}
    (him : (cross P (P * Rsl) (seg i t)).im = 0)
    (hres : zsign (resultantZ i) = -1) :
    (cross P (P * Rsl) (seg i t)).re < 0 := by
  set L0 := (cross P (P * Rsl) (V i)).im with hL0
  set L1 := (cross P (P * Rsl) (V (i + 1))).im with hL1
  set Q0 := (cross P (P * Rsl) (V i)).re with hQ0
  set Q1 := (cross P (P * Rsl) (V (i + 1))).re with hQ1
  set Q01 := rePolar (V i) (V (i + 1)) with hQ01
  set f := frac i t with hf
  have hL : (1 - f) * L0 + f * L1 = 0 := by
    rw [← imCross_seg]; exact him
  have hexpr : L1 ^ 2 * Q0 - 2 * L0 * L1 * Q01 + L0 ^ 2 * Q1 < 0 := by
    have h := zsign_neg hres
    rw [zeval_resultantZ] at h
    nlinarith
  by_cases hLL : L0 = L1
  · rw [hLL] at hL
    have : L1 = 0 := by linarith
    have e : L1 ^ 2 * Q0 - 2 * L0 * L1 * Q01 + L0 ^ 2 * Q1 = 0 := by
      rw [hLL, this]; norm_num
    rw [e] at hexpr
    exact (lt_irrefl 0 hexpr).elim
  · have hne : L0 - L1 ≠ 0 := sub_ne_zero.mpr hLL
    have hf_eq : f = L0 / (L0 - L1) := by
      rw [eq_div_iff hne]
      linarith [hL]
    rw [reCross_seg, ← hf, hf_eq, ← hQ0, ← hQ1, ← hQ01]
    have hden : (0:ℝ) < (L0 - L1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hLL)
    have e : (1 - L0 / (L0 - L1)) ^ 2 * Q0
        + 2 * (L0 / (L0 - L1)) * (1 - L0 / (L0 - L1)) * Q01
        + (L0 / (L0 - L1)) ^ 2 * Q1
        = (L1 ^ 2 * Q0 - 2 * L0 * L1 * Q01 + L0 ^ 2 * Q1)
          / (L0 - L1) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact div_neg_of_neg_of_pos hexpr hden

/-! ## Change split and reversal -/

/-- Argument change splits at an interior parameter. -/
theorem change_split {u : I → ℂ} (hu : Clear u) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) :
    change u
      = change (fun s : I => u ⟨a * s, by
          constructor
          · exact mul_nonneg ha.le s.2.1
          · nlinarith [s.2.1, s.2.2, ha, ha1]⟩)
        + change (fun s : I => u ⟨a + (1 - a) * s, by
          constructor
          · nlinarith [s.2.1, ha, ha1]
          · nlinarith [s.2.1, s.2.2, ha, ha1]⟩) := by
  obtain ⟨l, hl⟩ := hu.lift
  have hleft : Reads (fun s : I => u ⟨a * s, by
        constructor
        · exact mul_nonneg ha.le s.2.1
        · nlinarith [s.2.1, s.2.2, ha, ha1]⟩)
      (fun s : I => l ⟨a * s, by
        constructor
        · exact mul_nonneg ha.le s.2.1
        · nlinarith [s.2.1, s.2.2, ha, ha1]⟩) := by
    refine ⟨?_, fun s => hl.2 _⟩
    apply hl.1.comp
    apply Continuous.subtype_mk
    fun_prop
  have hright : Reads (fun s : I => u ⟨a + (1 - a) * s, by
        constructor
        · nlinarith [s.2.1, ha, ha1]
        · nlinarith [s.2.1, s.2.2, ha, ha1]⟩)
      (fun s : I => l ⟨a + (1 - a) * s, by
        constructor
        · nlinarith [s.2.1, ha, ha1]
        · nlinarith [s.2.1, s.2.2, ha, ha1]⟩) := by
    refine ⟨?_, fun s => hl.2 _⟩
    apply hl.1.comp
    apply Continuous.subtype_mk
    fun_prop
  rw [hl.eval, hleft.eval, hright.eval]
  simp only [show ((1 : I) : ℝ) = 1 from rfl,
    show ((0 : I) : ℝ) = 0 from rfl, mul_one, mul_zero, add_zero,
    show (⟨(0 : ℝ), by norm_num⟩ : I) = 0 from rfl,
    show (⟨(1 : ℝ), by norm_num⟩ : I) = 1 from rfl]
  ring_nf
  show l 1 - l 0 = -l 0 + l 1
  ring

/-- Argument change negates under reversal. -/
theorem change_reverse {u : I → ℂ} (hu : Clear u) :
    change (fun s : I => u ⟨1 - s, by
        constructor <;> linarith [s.2.1, s.2.2]⟩)
      = -change u := by
  obtain ⟨l, hl⟩ := hu.lift
  have hrev : Reads (fun s : I => u ⟨1 - s, by
        constructor <;> linarith [s.2.1, s.2.2]⟩)
      (fun s : I => l ⟨1 - s, by
        constructor <;> linarith [s.2.1, s.2.2]⟩) := by
    refine ⟨?_, fun s => hl.2 _⟩
    apply hl.1.comp
    apply Continuous.subtype_mk
    fun_prop
  rw [hl.eval, hrev.eval]
  simp only [show ((1 : I) : ℝ) = 1 from rfl,
    show ((0 : I) : ℝ) = 0 from rfl,
    show (⟨(0 : ℝ), by norm_num⟩ : I) = 0 from rfl,
    show (⟨(1 : ℝ), by norm_num⟩ : I) = 1 from rfl, sub_self, sub_zero]
  show l 0 - l 1 = -(l 1 - l 0)
  ring


/-! ## Gap and far arc argument changes -/

theorem cross_clear (a b : ℝ) :
    Clear (fun s : I => cross P (P * Rsl) (γ (a + s * b))) := by
  have hγ : Continuous (fun s : I => γ (a + s * b)) :=
    continuous_γ.comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
  constructor
  · unfold cross
    apply Continuous.mul
    · exact hγ.sub continuous_const
    · exact Complex.continuous_conj.comp (hγ.sub continuous_const)
  · intro s
    unfold cross
    apply mul_ne_zero (sub_ne_zero.mpr (γ_avoid _).1)
    intro h
    apply sub_ne_zero.mpr (γ_avoid _).2
    have h2 := congrArg (starRingEnd ℂ) h
    simpa using h2

theorem cross_Rsl_re : (cross P (P * Rsl) Rsl).re = 1 / 2 - Real.sqrt 3 / 2 := by
  simp [cross, P, Rsl, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring_nf

theorem cross_Rsl_im : (cross P (P * Rsl) Rsl).im = 1 / 2 - Real.sqrt 3 / 2 := by
  simp [cross, P, Rsl, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring_nf
  rw [sqrt3_sq]
  ring

theorem sqrt3_gt_one : 1 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt3_lt_two : Real.sqrt 3 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Segment location from parameter bounds. -/
theorem γ_eq_seg_of_bounds {i : ℕ} (hi : i < 21) {t lo hi' : ℝ}
    (hlo : τ i ≤ lo) (hhi : hi' ≤ τ (i + 1))
    (ht : lo ≤ t) (ht' : t ≤ hi') (ht1 : t < 1) :
    γ t = seg i t ∧ t ∈ Icc (τ i) (τ (i + 1)) :=
  ⟨γ_eq_seg hi ⟨le_trans hlo ht, le_trans ht' hhi⟩ ht1,
   ⟨le_trans hlo ht, le_trans ht' hhi⟩⟩

theorem γ_eq_seg_shift_of_bounds {i : ℕ} (hi : i < 4) {t lo hi' : ℝ}
    (hlo : τ i ≤ lo) (hhi : hi' ≤ τ (i + 1))
    (ht : lo ≤ t - 1) (ht' : t - 1 ≤ hi') :
    γ t = seg i (t - 1) ∧ t - 1 ∈ Icc (τ i) (τ (i + 1)) := by
  have hγ : γ t = γ (t - 1) := by
    have h := γ_periodic (t - 1)
    rwa [sub_add_cancel] at h
  have ht1 : t - 1 < 1 := by
    have hτ : τ (i + 1) ≤ 1 / 2 := by
      interval_cases i <;> norm_num [τ]
    linarith [le_trans ht' hhi]
  have h1 : γ t = seg i (t - 1) := by
    rw [hγ]
    exact γ_eq_seg (by omega) ⟨le_trans hlo ht, le_trans ht' hhi⟩ ht1
  exact ⟨h1, ⟨le_trans hlo ht, le_trans ht' hhi⟩⟩

/-- Contact fraction on segment 4. -/
noncomputable def uGap : ℝ := (170 - 30 * Real.sqrt 3) / 131

/-- Contact fraction on segment 16. -/
noncomputable def uFar : ℝ := (77 + 86 * Real.sqrt 3) / 229

theorem imCross_V4 : (cross P (P * Rsl) (V 4)).im
    = 1 / 2 - Real.sqrt 3 / 2 := by
  rw [V_four]; exact cross_Rsl_im

theorem imCross_V5 : (cross P (P * Rsl) (V 5)).im
    = (12 - 6 * Real.sqrt 3) / 40 := by
  rw [imCross_vertex]
  simp [VZ, imZ, zeval]
  ring

theorem imCross_V16 : (cross P (P * Rsl) (V 16)).im
    = (17 + 7 * Real.sqrt 3) / 40 := by
  rw [imCross_vertex]
  simp [VZ, imZ, zeval]

theorem imCross_V17 : (cross P (P * Rsl) (V 17)).im
    = (10 - 6 * Real.sqrt 3) / 40 := by
  rw [imCross_vertex]
  simp [VZ, imZ, zeval]
  ring

theorem contact_im_gap :
    (1 - uGap) * (cross P (P * Rsl) (V 4)).im
      + uGap * (cross P (P * Rsl) (V 5)).im = 0 := by
  rw [imCross_V4, imCross_V5]
  unfold uGap
  field_simp
  ring_nf
  rw [sqrt3_sq]
  norm_num

theorem contact_im_far :
    (1 - uFar) * (cross P (P * Rsl) (V 16)).im
      + uFar * (cross P (P * Rsl) (V 17)).im = 0 := by
  rw [imCross_V16, imCross_V17]
  unfold uFar
  field_simp
  ring_nf
  rw [sqrt3_sq]
  norm_num


theorem cross_zero_im : (cross P (P * Rsl) 0).im = -Real.sqrt 3 := by
  simp [cross, P, Rsl, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

theorem γ_one : γ 1 = 0 := by
  have h := γ_periodic 0
  simp only [zero_add] at h
  rw [h]
  have h0 := γ_eq_seg (i := 0) (by norm_num) (t := 0)
    ⟨by norm_num [τ], by norm_num [τ]⟩ (by norm_num)
  rw [h0, show (0 : ℝ) = τ 0 from rfl, seg_left (by norm_num), V_zero]

theorem γ_three_halves : γ (3 / 2) = Rsl := by
  have h := γ_periodic (1 / 2)
  have e : (1 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
  rw [e] at h
  rw [h, γ_half]

set_option maxHeartbeats 800000 in
/-- Gap-arc argument change is `-2π`: the single segment
crossing on segment 4, with the segment-6 imaginary zero
at positive real part. -/
theorem gap_change :
    change (fun s : I => cross P (P * Rsl)
      (γ (1 / 2 + s * (3 / 5 - 1 / 2)))) = -(2 * π) := by
  apply change_eq_neg_two_pi_of_crossing (cross_clear _ _)
    (t₀ := ⟨51 / 131 - 9 * Real.sqrt 3 / 131, by
      constructor <;> nlinarith [sqrt3_lt_two, sqrt3_pos]⟩)
    (t₁ := ⟨3 / 10, by norm_num⟩)
  · -- 0 < t₀
    show (0 : ℝ) < 51 / 131 - 9 * Real.sqrt 3 / 131
    nlinarith [sqrt3_lt_two]
  · -- t₀ < t₁
    show 51 / 131 - 9 * Real.sqrt 3 / 131 < 3 / 10
    nlinarith [sqrt3_sq, sqrt3_pos]
  · -- t₁ < 1
    show (3 : ℝ) / 10 < 1
    norm_num
  · -- hcontact
    have ht : (1 : ℝ) / 2 + (51 / 131 - 9 * Real.sqrt 3 / 131)
        * (3 / 5 - 1 / 2) ∈ Icc (τ 4) (τ (4 + 1)) := by
      constructor <;> norm_num [τ] <;>
        nlinarith [sqrt3_lt_two, sqrt3_pos, sqrt3_sq]
    have hγ := γ_eq_seg (i := 4) (by norm_num) ht (by
      nlinarith [sqrt3_pos])
    have hfrac : frac 4 (1 / 2 + (51 / 131 - 9 * Real.sqrt 3 / 131)
        * (3 / 5 - 1 / 2)) = uGap := by
      unfold frac uGap
      norm_num [τ]
      field_simp
      ring
    have him : (cross P (P * Rsl) (seg 4
        (1 / 2 + (51 / 131 - 9 * Real.sqrt 3 / 131)
          * (3 / 5 - 1 / 2)))).im = 0 := by
      rw [imCross_seg, hfrac]
      exact contact_im_gap
    constructor
    · show (cross P (P * Rsl) (γ (1 / 2
          + (51 / 131 - 9 * Real.sqrt 3 / 131) * (3 / 5 - 1 / 2)))).im = 0
      rw [hγ]; exact him
    · show (cross P (P * Rsl) (γ (1 / 2
          + (51 / 131 - 9 * Real.sqrt 3 / 131) * (3 / 5 - 1 / 2)))).re < 0
      rw [hγ]
      exact reCross_neg_of_imCross_eq_zero him (by decide)
  · -- hbefore
    intro s hs hcon
    obtain ⟨hre, him⟩ := hcon
    have hs' : (s : ℝ) ≤ 51 / 131 - 9 * Real.sqrt 3 / 131 := hs
    set t : ℝ := 1 / 2 + s * (3 / 5 - 1 / 2) with ht_def
    have ht : t ∈ Icc (τ 4) (τ (4 + 1)) := by
      constructor <;> norm_num [τ] at * <;>
        nlinarith [s.2.1, hs', sqrt3_lt_two, sqrt3_pos, sqrt3_sq]
    have hγ := γ_eq_seg (i := 4) (by norm_num) ht (by
      rw [ht_def]; nlinarith [s.2.2])
    rw [hγ] at hre him
    have hre' := reCross_neg_of_imCross_eq_zero him (by decide)
    linarith
  · -- hafter
    intro s hs hcon
    obtain ⟨hre, him⟩ := hcon
    have hs' : 51 / 131 - 9 * Real.sqrt 3 / 131 < (s : ℝ) := hs
    set t : ℝ := 1 / 2 + s * (3 / 5 - 1 / 2) with ht_def
    have ht_lo : (1 : ℝ) / 2 ≤ t := by nlinarith [s.2.1]
    have ht_hi : t ≤ 3 / 5 := by nlinarith [s.2.2]
    by_cases h5 : t ≤ 53 / 100
    · have ht : t ∈ Icc (τ 4) (τ (4 + 1)) := by
        constructor <;> norm_num [τ] <;> linarith
      have hγ := γ_eq_seg (i := 4) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
      rw [hγ] at him
      have him_eq : (cross P (P * Rsl) (seg 4 t)).im
          = (frac 4 t - uGap)
            * ((cross P (P * Rsl) (V 5)).im
              - (cross P (P * Rsl) (V 4)).im) := by
        rw [imCross_seg]
        linear_combination contact_im_gap
      have hfrac : uGap < frac 4 t := by
        unfold frac uGap
        norm_num [τ]
        nlinarith [hs', sqrt3_pos]
      have hdiff : 0 < (cross P (P * Rsl) (V 5)).im
          - (cross P (P * Rsl) (V 4)).im := by
        rw [imCross_V5, imCross_V4]
        nlinarith [sqrt3_gt_one]
      rw [him_eq] at him
      have : 0 < (frac 4 t - uGap)
          * ((cross P (P * Rsl) (V 5)).im
            - (cross P (P * Rsl) (V 4)).im) :=
        mul_pos (by linarith) hdiff
      linarith
    · by_cases h6 : t ≤ 14 / 25
      · have ht : t ∈ Icc (τ 5) (τ (5 + 1)) := by
          constructor <;> norm_num [τ] <;> linarith
        have hγ := γ_eq_seg (i := 5) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
        rw [hγ] at him
        have hpos := imCross_seg_pos_of_zsign (i := 5) (by norm_num) ht
          (by decide) (by decide)
        linarith
      · by_cases h7 : t ≤ 29 / 50
        · have ht : t ∈ Icc (τ 6) (τ (6 + 1)) := by
            constructor <;> norm_num [τ] <;> linarith
          have hγ := γ_eq_seg (i := 6) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
          rw [hγ] at hre him
          have hre' := reCross_pos_of_imCross_eq_zero him (by decide)
          linarith
        · have ht : t ∈ Icc (τ 7) (τ (7 + 1)) := by
            constructor <;> norm_num [τ] <;> linarith
          have hγ := γ_eq_seg (i := 7) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
          rw [hγ] at him
          have hneg := imCross_seg_neg_of_zsign (i := 7) (by norm_num) ht
            (by decide) (by decide)
          linarith
  · -- him
    intro s hs0 hs1
    have hs0' : 51 / 131 - 9 * Real.sqrt 3 / 131 ≤ (s : ℝ) := hs0
    have hs1' : (s : ℝ) ≤ 3 / 10 := hs1
    set t : ℝ := 1 / 2 + s * (3 / 5 - 1 / 2) with ht_def
    have ht : t ∈ Icc (τ 4) (τ (4 + 1)) := by
      constructor <;> norm_num [τ] at * <;>
        nlinarith [s.2.1, hs1', sqrt3_pos]
    have hγ := γ_eq_seg (i := 4) (by norm_num) ht (by
      rw [ht_def]; nlinarith [s.2.2])
    show 0 ≤ (cross P (P * Rsl) (γ t)).im
    rw [hγ]
    have him_eq : (cross P (P * Rsl) (seg 4 t)).im
        = (frac 4 t - uGap)
          * ((cross P (P * Rsl) (V 5)).im
            - (cross P (P * Rsl) (V 4)).im) := by
      rw [imCross_seg]
      linear_combination contact_im_gap
    rw [him_eq]
    apply mul_nonneg _ (by
      rw [imCross_V5, imCross_V4]; nlinarith [sqrt3_gt_one])
    have hfrac : uGap ≤ frac 4 t := by
      unfold frac uGap
      norm_num [τ]
      nlinarith [hs0', sqrt3_pos]
    linarith
  · -- him₁
    show 0 < (cross P (P * Rsl)
      (γ (1 / 2 + (3 / 10 : ℝ) * (3 / 5 - 1 / 2)))).im
    have ht : (1 : ℝ) / 2 + (3 / 10) * (3 / 5 - 1 / 2) = τ 5 := by
      norm_num [τ]
    rw [ht]
    have hγ := γ_eq_seg (i := 5) (by norm_num) (t := τ 5)
      ⟨le_refl _, by norm_num [τ]⟩ (by norm_num [τ])
    rw [hγ, seg_left (by norm_num), imCross_V5]
    nlinarith [sqrt3_lt_two]


  · -- hloop
    show cross P (P * Rsl) (γ (1 / 2 + ((1 : I) : ℝ) * (3 / 5 - 1 / 2)))
      = cross P (P * Rsl) (γ (1 / 2 + ((0 : I) : ℝ) * (3 / 5 - 1 / 2)))
    simp only [show ((1 : I) : ℝ) = 1 from rfl,
      show ((0 : I) : ℝ) = 0 from rfl]
    norm_num only [one_mul, zero_mul, add_zero]
    rw [γ_three_fifths, γ_half]
    exact (cross_R_eq_cross_I norm_Rsl).symm
  · -- hstart
    show (cross P (P * Rsl)
        (γ (1 / 2 + ((0 : I) : ℝ) * (3 / 5 - 1 / 2)))).re < 0 ∧
      (cross P (P * Rsl)
        (γ (1 / 2 + ((0 : I) : ℝ) * (3 / 5 - 1 / 2)))).im < 0
    simp only [show ((0 : I) : ℝ) = 0 from rfl, zero_mul, add_zero]
    rw [γ_half, cross_Rsl_re, cross_Rsl_im]
    constructor <;> linarith [sqrt3_gt_one]
set_option maxHeartbeats 800000 in
/-- Far-arc argument change, traversed in reverse, is
`-2π`: the single segment crossing on segment 16, with
the segment-14 imaginary zero at positive real part. -/
theorem far_rev_change :
    change (fun s : I => cross P (P * Rsl)
      (γ (3 / 2 + s * (-9 / 10)))) = -(2 * π) := by
  apply change_eq_neg_two_pi_of_crossing (cross_clear _ _)
    (t₀ := ⟨2188 / 3435 - 86 * Real.sqrt 3 / 10305, by
      constructor <;> nlinarith [sqrt3_lt_two, sqrt3_pos]⟩)
    (t₁ := ⟨29 / 45, by norm_num⟩)
  · show (0 : ℝ) < 2188 / 3435 - 86 * Real.sqrt 3 / 10305
    nlinarith [sqrt3_lt_two]
  · show 2188 / 3435 - 86 * Real.sqrt 3 / 10305 < 29 / 45
    nlinarith [sqrt3_pos]
  · show (29 : ℝ) / 45 < 1
    norm_num
  · -- hcontact
    have ht : (3 : ℝ) / 2 + (2188 / 3435 - 86 * Real.sqrt 3 / 10305)
        * (-9 / 10) ∈ Icc (τ 16) (τ (16 + 1)) := by
      constructor <;> norm_num [τ] <;>
        nlinarith [sqrt3_lt_two, sqrt3_pos, sqrt3_sq]
    have hγ := γ_eq_seg (i := 16) (by norm_num) ht
      (lt_of_le_of_lt ht.2 (by norm_num [τ]))
    have hfrac : frac 16 (3 / 2
        + (2188 / 3435 - 86 * Real.sqrt 3 / 10305) * (-9 / 10))
        = uFar := by
      unfold frac uFar
      norm_num [τ]
      field_simp
      ring
    have him : (cross P (P * Rsl) (seg 16
        (3 / 2 + (2188 / 3435 - 86 * Real.sqrt 3 / 10305)
          * (-9 / 10)))).im = 0 := by
      rw [imCross_seg, hfrac]
      exact contact_im_far
    constructor
    · show (cross P (P * Rsl) (γ (3 / 2
          + (2188 / 3435 - 86 * Real.sqrt 3 / 10305)
            * (-9 / 10)))).im = 0
      rw [hγ]; exact him
    · show (cross P (P * Rsl) (γ (3 / 2
          + (2188 / 3435 - 86 * Real.sqrt 3 / 10305)
            * (-9 / 10)))).re < 0
      rw [hγ]
      exact reCross_neg_of_imCross_eq_zero him (by decide)
  · -- hbefore: t at or after contact, up to 3/2
    intro s hs hcon
    obtain ⟨hre, him⟩ := hcon
    have hs' : (s : ℝ) ≤ 2188 / 3435 - 86 * Real.sqrt 3 / 10305 := hs
    set t : ℝ := 3 / 2 + s * (-9 / 10) with ht_def
    have ht_lo : (3 : ℝ) / 2 + (2188 / 3435
        - 86 * Real.sqrt 3 / 10305) * (-9 / 10) ≤ t := by
      nlinarith [hs']
    have ht_hi : t ≤ 3 / 2 := by nlinarith [s.2.1]
    by_cases h17 : t ≤ 47 / 50
    · have ht : t ∈ Icc (τ 16) (τ (16 + 1)) := by
        constructor <;> norm_num [τ] at * <;>
          nlinarith [ht_lo, sqrt3_lt_two, sqrt3_pos, sqrt3_sq]
      have hγ := γ_eq_seg (i := 16) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
      rw [hγ] at hre him
      have hre' := reCross_neg_of_imCross_eq_zero him (by decide)
      linarith
    · by_cases h18 : t ≤ 24 / 25
      · have ht : t ∈ Icc (τ 17) (τ (17 + 1)) := by
          constructor <;> norm_num [τ] <;> linarith
        have hγ := γ_eq_seg (i := 17) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
        rw [hγ] at him
        have hneg := imCross_seg_neg_of_zsign (i := 17) (by norm_num) ht
          (by decide) (by decide)
        linarith
      · by_cases h19 : t ≤ 97 / 100
        · have ht : t ∈ Icc (τ 18) (τ (18 + 1)) := by
            constructor <;> norm_num [τ] <;> linarith
          have hγ := γ_eq_seg (i := 18) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
          rw [hγ] at him
          have hneg := imCross_seg_neg_of_zsign (i := 18) (by norm_num) ht
            (by decide) (by decide)
          linarith
        · by_cases h20 : t ≤ 49 / 50
          · have ht : t ∈ Icc (τ 19) (τ (19 + 1)) := by
              constructor <;> norm_num [τ] <;> linarith
            have hγ := γ_eq_seg (i := 19) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
            rw [hγ] at him
            have hneg := imCross_seg_neg_of_zsign (i := 19) (by norm_num) ht
              (by decide) (by decide)
            linarith
          · by_cases h21 : t ≤ 1
            · by_cases ht1 : t < 1
              · have ht : t ∈ Icc (τ 20) (τ (20 + 1)) := by
                  constructor <;> norm_num [τ] <;> linarith
                have hγ := γ_eq_seg (i := 20) (by norm_num) ht ht1
                rw [hγ] at him
                have hneg := imCross_seg_neg_of_zsign (i := 20) (by norm_num) ht
                  (by decide) (by decide)
                linarith
              · have ht_eq : t = 1 := by linarith
                rw [ht_eq, γ_one, cross_zero_im] at him
                nlinarith [sqrt3_pos]
            · by_cases h1 : t - 1 ≤ 3 / 20
              · have ht : t - 1 ∈ Icc (τ 0) (τ (0 + 1)) := by
                  constructor <;> norm_num [τ] <;> linarith
                have hγ : γ t = seg 0 (t - 1) :=
                  (γ_eq_seg_shift_of_bounds (i := 0) (lo := 0) (hi' := 3 / 20) (by norm_num)
                    (by norm_num [τ]) (by norm_num [τ]) (by linarith)
                    (by linarith)).1
                rw [hγ] at him
                have hneg := imCross_seg_neg_of_zsign (i := 0) (by norm_num) ht
                  (by decide) (by decide)
                linarith
              · by_cases h2 : t - 1 ≤ 3 / 10
                · have ht : t - 1 ∈ Icc (τ 1) (τ (1 + 1)) := by
                    constructor <;> norm_num [τ] <;> linarith
                  have hγ : γ t = seg 1 (t - 1) :=
                    (γ_eq_seg_shift_of_bounds (i := 1) (lo := 3 / 20) (hi' := 3 / 10) (by norm_num)
                    (by norm_num [τ]) (by norm_num [τ]) (by linarith)
                    (by linarith)).1
                  rw [hγ] at him
                  have hneg := imCross_seg_neg_of_zsign (i := 1) (by norm_num) ht
                    (by decide) (by decide)
                  linarith
                · by_cases h3 : t - 1 ≤ 2 / 5
                  · have ht : t - 1 ∈ Icc (τ 2) (τ (2 + 1)) := by
                      constructor <;> norm_num [τ] <;> linarith
                    have hγ : γ t = seg 2 (t - 1) :=
                      (γ_eq_seg_shift_of_bounds (i := 2) (lo := 3 / 10) (hi' := 2 / 5) (by norm_num)
                      (by norm_num [τ]) (by norm_num [τ]) (by linarith)
                      (by linarith)).1
                    rw [hγ] at him
                    have hneg := imCross_seg_neg_of_zsign (i := 2) (by norm_num) ht
                      (by decide) (by decide)
                    linarith
                  · have ht : t - 1 ∈ Icc (τ 3) (τ (3 + 1)) := by
                      constructor <;> norm_num [τ] <;> linarith
                    have hγ : γ t = seg 3 (t - 1) :=
                      (γ_eq_seg_shift_of_bounds (i := 3) (lo := 2 / 5) (hi' := 1 / 2) (by norm_num)
                      (by norm_num [τ]) (by norm_num [τ]) (by linarith)
                      (by linarith)).1
                    rw [hγ] at him
                    have hneg := imCross_seg_neg_of_zsign (i := 3) (by norm_num) ht
                      (by decide) (by decide)
                    linarith
  · -- hafter: t before contact, from 3/5
    intro s hs hcon
    obtain ⟨hre, him⟩ := hcon
    have hs' : 2188 / 3435 - 86 * Real.sqrt 3 / 10305 < (s : ℝ) := hs
    set t : ℝ := 3 / 2 + s * (-9 / 10) with ht_def
    have ht_lo : (3 : ℝ) / 5 ≤ t := by nlinarith [s.2.2]
    have ht_hi : t < 3 / 2 + (2188 / 3435
        - 86 * Real.sqrt 3 / 10305) * (-9 / 10) := by
      nlinarith [hs']
    by_cases h9 : t ≤ 7 / 10
    · have ht : t ∈ Icc (τ 8) (τ (8 + 1)) := by
        constructor <;> norm_num [τ] <;> linarith
      have hγ := γ_eq_seg (i := 8) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
      rw [hγ] at him
      have hneg := imCross_seg_neg_of_zsign (i := 8) (by norm_num) ht
        (by decide) (by decide)
      linarith
    · by_cases h10 : t ≤ 37 / 50
      · have ht : t ∈ Icc (τ 9) (τ (9 + 1)) := by
          constructor <;> norm_num [τ] <;> linarith
        have hγ := γ_eq_seg (i := 9) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
        rw [hγ] at him
        have hneg := imCross_seg_neg_of_zsign (i := 9) (by norm_num) ht
          (by decide) (by decide)
        linarith
      · by_cases h11 : t ≤ 39 / 50
        · have ht : t ∈ Icc (τ 10) (τ (10 + 1)) := by
            constructor <;> norm_num [τ] <;> linarith
          have hγ := γ_eq_seg (i := 10) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
          rw [hγ] at him
          have hneg := imCross_seg_neg_of_zsign (i := 10) (by norm_num) ht
            (by decide) (by decide)
          linarith
        · by_cases h12 : t ≤ 41 / 50
          · have ht : t ∈ Icc (τ 11) (τ (11 + 1)) := by
              constructor <;> norm_num [τ] <;> linarith
            have hγ := γ_eq_seg (i := 11) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
            rw [hγ] at him
            have hneg := imCross_seg_neg_of_zsign (i := 11) (by norm_num) ht
              (by decide) (by decide)
            linarith
          · by_cases h13 : t ≤ 21 / 25
            · have ht : t ∈ Icc (τ 12) (τ (12 + 1)) := by
                constructor <;> norm_num [τ] <;> linarith
              have hγ := γ_eq_seg (i := 12) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
              rw [hγ] at him
              have hneg := imCross_seg_neg_of_zsign (i := 12) (by norm_num) ht
                (by decide) (by decide)
              linarith
            · by_cases h14 : t ≤ 43 / 50
              · have ht : t ∈ Icc (τ 13) (τ (13 + 1)) := by
                  constructor <;> norm_num [τ] <;> linarith
                have hγ := γ_eq_seg (i := 13) (by norm_num) ht (lt_of_le_of_lt ht.2 (by norm_num [τ]))
                rw [hγ] at him
                have hneg := imCross_seg_neg_of_zsign (i := 13) (by norm_num) ht
                  (by decide) (by decide)
                linarith
              · by_cases h15 : t ≤ 89 / 100
                · have ht : t ∈ Icc (τ 14) (τ (14 + 1)) := by
                    constructor <;> norm_num [τ] <;> linarith
                  have hγ := γ_eq_seg (i := 14) (by norm_num) ht
                    (lt_of_le_of_lt ht.2 (by norm_num [τ]))
                  rw [hγ] at hre him
                  have hre' := reCross_pos_of_imCross_eq_zero him
                    (by decide)
                  linarith
                · by_cases h16 : t ≤ 23 / 25
                  · have ht : t ∈ Icc (τ 15) (τ (15 + 1)) := by
                      constructor <;> norm_num [τ] <;> linarith
                    have hγ := γ_eq_seg (i := 15) (by norm_num) ht
                      (lt_of_le_of_lt ht.2 (by norm_num [τ]))
                    rw [hγ] at him
                    have hpos := imCross_seg_pos_of_zsign (i := 15)
                      (by norm_num) ht (by decide) (by decide)
                    linarith
                  · have ht : t ∈ Icc (τ 16) (τ (16 + 1)) := by
                      constructor <;> norm_num [τ] at * <;>
                        nlinarith [ht_hi, sqrt3_pos, sqrt3_lt_two, sqrt3_sq]
                    have hγ := γ_eq_seg (i := 16) (by norm_num) ht
                      (lt_of_le_of_lt ht.2 (by norm_num [τ]))
                    rw [hγ] at him
                    have him_eq : (cross P (P * Rsl) (seg 16 t)).im
                        = (frac 16 t - uFar)
                          * ((cross P (P * Rsl) (V 17)).im
                            - (cross P (P * Rsl) (V 16)).im) := by
                      rw [imCross_seg]
                      linear_combination contact_im_far
                    have hfrac : frac 16 t < uFar := by
                      unfold frac uFar
                      norm_num [τ]
                      nlinarith [ht_hi, sqrt3_pos, sqrt3_lt_two, sqrt3_sq]
                    have hdiff : (cross P (P * Rsl) (V 17)).im
                        - (cross P (P * Rsl) (V 16)).im < 0 := by
                      rw [imCross_V17, imCross_V16]
                      nlinarith [sqrt3_pos]
                    rw [him_eq] at him
                    have hpos : 0 < (frac 16 t - uFar)
                        * ((cross P (P * Rsl) (V 17)).im
                          - (cross P (P * Rsl) (V 16)).im) :=
                      mul_pos_of_neg_of_neg (by linarith) hdiff
                    linarith
  · -- him
    intro s hs0 hs1
    have hs0' : 2188 / 3435 - 86 * Real.sqrt 3 / 10305 ≤ (s : ℝ) := hs0
    have hs1' : (s : ℝ) ≤ 29 / 45 := hs1
    set t : ℝ := 3 / 2 + s * (-9 / 10) with ht_def
    have ht : t ∈ Icc (τ 16) (τ (16 + 1)) := by
      constructor <;> norm_num [τ] at * <;>
        nlinarith [hs0', hs1', sqrt3_pos, sqrt3_lt_two, sqrt3_sq]
    have hγ := γ_eq_seg (i := 16) (by norm_num) ht
      (lt_of_le_of_lt ht.2 (by norm_num [τ]))
    show 0 ≤ (cross P (P * Rsl) (γ t)).im
    rw [hγ]
    have him_eq : (cross P (P * Rsl) (seg 16 t)).im
        = (frac 16 t - uFar)
          * ((cross P (P * Rsl) (V 17)).im
            - (cross P (P * Rsl) (V 16)).im) := by
      rw [imCross_seg]
      linear_combination contact_im_far
    rw [him_eq]
    apply mul_nonneg_of_nonpos_of_nonpos
    · have hfrac : frac 16 t ≤ uFar := by
        unfold frac uFar
        norm_num [τ]
        nlinarith [hs0', sqrt3_pos, sqrt3_lt_two]
      linarith
    · rw [imCross_V17, imCross_V16]
      nlinarith [sqrt3_pos]
  · -- him₁
    show 0 < (cross P (P * Rsl)
      (γ (3 / 2 + (29 / 45 : ℝ) * (-9 / 10)))).im
    have ht : (3 : ℝ) / 2 + (29 / 45) * (-9 / 10) = τ 16 := by
      norm_num [τ]
    rw [ht]
    have hγ := γ_eq_seg (i := 16) (by norm_num) (t := τ 16)
      ⟨le_refl _, by norm_num [τ]⟩ (by norm_num [τ])
    rw [hγ, seg_left (by norm_num), imCross_V16]
    nlinarith [sqrt3_pos]


  · -- hloop
    show cross P (P * Rsl) (γ (3 / 2 + ((1 : I) : ℝ) * (-9 / 10)))
      = cross P (P * Rsl) (γ (3 / 2 + ((0 : I) : ℝ) * (-9 / 10)))
    simp only [show ((1 : I) : ℝ) = 1 from rfl,
      show ((0 : I) : ℝ) = 0 from rfl]
    norm_num only [one_mul, zero_mul, add_zero]
    rw [γ_three_fifths, γ_three_halves]
    exact (cross_R_eq_cross_I norm_Rsl).symm
  · -- hstart
    show (cross P (P * Rsl)
        (γ (3 / 2 + ((0 : I) : ℝ) * (-9 / 10)))).re < 0 ∧
      (cross P (P * Rsl)
        (γ (3 / 2 + ((0 : I) : ℝ) * (-9 / 10)))).im < 0
    simp only [show ((0 : I) : ℝ) = 0 from rfl, zero_mul, add_zero]
    rw [γ_three_halves, cross_Rsl_re, cross_Rsl_im]
    constructor <;> linarith [sqrt3_gt_one]

set_option maxHeartbeats 800000 in
/-- Far-arc argument change is `+2π`. -/
theorem far_change :
    change (fun s : I => cross P (P * Rsl)
      (γ (3 / 5 + s * (9 / 10)))) = 2 * π := by
  have hrev := change_reverse (cross_clear (3 / 5) (9 / 10))
  have heq : (fun s : I => (fun s : I => cross P (P * Rsl)
        (γ (3 / 5 + s * (9 / 10))))
        ⟨1 - s, by constructor <;> linarith [s.2.1, s.2.2]⟩)
      = (fun s : I => cross P (P * Rsl)
          (γ (3 / 2 + s * (-9 / 10)))) := by
    funext s
    show cross P (P * Rsl) (γ (3 / 5 + (1 - (s : ℝ)) * (9 / 10)))
      = cross P (P * Rsl) (γ (3 / 2 + (s : ℝ) * (-9 / 10)))
    congr 2
    ring
  rw [heq, far_rev_change] at hrev
  linarith

set_option maxHeartbeats 800000 in
/-- Full-period cross-product argument change is zero:
gap `-2π` plus far `+2π`. -/
theorem cross_change_full :
    change (fun s : I => cross P (P * Rsl) (γ (1 / 2 + s))) = 0 := by
  have hu : Clear (fun s : I => cross P (P * Rsl)
      (γ (1 / 2 + s))) := by
    have h := cross_clear (1 / 2) 1
    simpa using h
  have hsplit := change_split hu (a := 1 / 10) (by norm_num)
    (by norm_num)
  have hleft : (fun s : I => (fun s : I => cross P (P * Rsl)
        (γ (1 / 2 + s)))
        ⟨1 / 10 * s, by
          constructor
          · exact mul_nonneg (by norm_num) s.2.1
          · nlinarith [s.2.1, s.2.2]⟩)
      = (fun s : I => cross P (P * Rsl)
          (γ (1 / 2 + s * (3 / 5 - 1 / 2)))) := by
    funext s
    show cross P (P * Rsl) (γ (1 / 2 + 1 / 10 * (s : ℝ)))
      = cross P (P * Rsl) (γ (1 / 2 + (s : ℝ) * (3 / 5 - 1 / 2)))
    congr 2
    ring
  have hright : (fun s : I => (fun s : I => cross P (P * Rsl)
        (γ (1 / 2 + s)))
        ⟨1 / 10 + (1 - 1 / 10) * s, by
          constructor
          · nlinarith [s.2.1]
          · nlinarith [s.2.1, s.2.2]⟩)
      = (fun s : I => cross P (P * Rsl)
          (γ (3 / 5 + s * (9 / 10)))) := by
    funext s
    show cross P (P * Rsl)
        (γ (1 / 2 + (1 / 10 + (1 - 1 / 10) * (s : ℝ))))
      = cross P (P * Rsl) (γ (3 / 5 + (s : ℝ) * (9 / 10)))
    congr 2
    ring
  rw [hleft, hright, gap_change, far_change] at hsplit
  linarith

set_option maxHeartbeats 800000 in
/-- The split-lobe polygon carries an unconditional
`Reading` with marks `r = 1/2`, `c = 3/5`, `R = Rsl`.
This is chart data only: the polygon still fails
`NoExtra` (reversed contact) and `T`-joining, so no
`UnitPair` promotion follows. -/
theorem splitLobe_reading :
    ∃ A : Reading, A.γ = γ ∧ A.r = 1 / 2 ∧ A.c = 3 / 5
      ∧ A.R = Rsl :=
  reading_of_data continuous_γ γ_periodic
    (fun u v h1 h2 => γ_inj h1 h2) γ_half γ_three_fifths
    (by norm_num) (by norm_num) norm_Rsl Rsl_ne_one γ_avoid
    cross_change_full
    (by rw [gap_change]; simp [Real.pi_pos.ne'])


end SquarePeg.SplitLobe
end
