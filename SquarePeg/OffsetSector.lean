import SquarePeg.OrderedKite
import SquarePeg.EndpointOrder
import SquarePeg.ProtectedMidpoint
import SquarePeg.AntipodalOffset
import Mathlib.Tactic.LinearCombination

/-!
# Offset-sector exclusion: bridge, confinement, and exact payoff

The offset-sector dichotomy (`Perpendicular.center_or_sector`) says a
perpendicular equal-chord family either contains a cyclically ordered
centered pair (a square) or a connected cyclically ordered family whose
normalized midpoint offset sweeps the open right sector
`|im w| < re w` at every slope in `(-1, 1)`.  This module sorts out
what "excluding the sector" would actually require:

* **Bridge.**  `CyclicMarks` for a chord pair is exactly the pair-level
  alternating condition `pairOrderSign p < 0`, the same orientation
  product that defines `EndpointOrder.Alternating` for centered
  configurations.  For a centered perpendicular pair the two signs
  agree on the nose.
* **Exclusion is false.**  On the exact carrier of the smooth
  two-mode curve `γ(w) = w + εw²` the sector alternative must occur,
  with constant offset modulus `2‖ε‖` (`sector_realized_twoMode`).
* **Confinement is not exclusion, and Jordan does not supply it.**
  Diagonal intersection is *equivalent* to `|re w| ≤ 1 ∧ |im w| ≤ 1`
  in the kite frame, but alternating endpoints on a general Jordan
  curve do not imply it (concave quadrilateral at `w = 2`: marks in
  strict cyclic order, diagonals disjoint).  It follows only under
  extra hypotheses such as convexity or clean chords.  Even where it
  holds, combined with the sector it gives `0 < re w ≤ 1`, and with
  the protected gap `η ≤ ‖w‖` under square exclusion: a compact
  sector annulus, not a contradiction.  Sector points with
  intersecting diagonals and `w ≠ 0` exist at the configuration level
  (`sector_point_not_excluded`).  Exclusion for the exact-carrier
  family is at least as strong as Toeplitz itself
  (`square_of_sector_exclusion`, `sector_of_no_square`) — and false,
  by the two-mode example.
* **Exact conditional payoffs.**  A sector family with arbitrarily
  small offsets forces a square at fixed scale (route (1),
  `square_of_sector_small_offsets`); that smallness is precisely what
  the protected gap forbids under square exclusion, so it is the
  missing geometric input, not a consequence of the sweep.

C4 and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.Exchange
open Set Real ChordAngle
open SquarePeg.EndpointOrder
open scoped ComplexConjugate

section OrientSigns

/-- Swapping the last two points negates the orientation determinant:
the two products are complex conjugates. -/
theorem orient_swap_right (x y z : ℂ) : orient x z y = -orient x y z := by
  unfold orient
  have h : conj (conj (y - x) * (z - x)) = conj (z - x) * (y - x) := by
    simp [map_mul, mul_comm]
  rw [← h, Complex.conj_im]

/-- Swapping the first two points negates the orientation determinant. -/
theorem orient_swap_left (x y z : ℂ) : orient y x z = -orient x y z := by
  simp only [orient, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Simultaneous rotation by a unit complex number preserves `orient`. -/
theorem orient_rotate {u : ℂ} (hu : ‖u‖ = 1) (x y z : ℂ) :
    orient (u * x) (u * y) (u * z) = orient x y z := by
  unfold orient
  have h : conj (u * (y - x)) * (u * (z - x)) =
      (conj u * u) * (conj (y - x) * (z - x)) := by
    simp [map_mul, mul_sub]
    ring
  rw [show u * y - u * x = u * (y - x) by ring,
    show u * z - u * x = u * (z - x) by ring, h]
  have hcu : conj u * u = 1 := by
    rw [Complex.conj_mul', hu]
    norm_num
  rw [hcu, one_mul]

/-- Closed form for the orientation determinant of two points on the
unit circle seen from `1`. -/
theorem orient_one_exp_exp (a b : ℝ) :
    orient 1 (Circle.exp a : ℂ) (Circle.exp b : ℂ) =
      -4 * Real.sin ((a - b) / 2) * Real.sin (a / 2) * Real.sin (b / 2) := by
  have h1 : orient 1 (Circle.exp a : ℂ) (Circle.exp b : ℂ) =
      Real.sin a - Real.sin b + Real.sin (b - a) := by
    simp [orient, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Real.sin_sub]
    ring
  rw [h1, Real.sin_sub_sin]
  have h2 : Real.sin (b - a) =
      -2 * Real.sin ((a - b) / 2) * Real.cos ((a - b) / 2) := by
    have h := Real.sin_two_mul ((b - a) / 2)
    rw [show 2 * ((b - a) / 2) = b - a by ring] at h
    rw [h]
    have hs : Real.sin ((b - a) / 2) = -Real.sin ((a - b) / 2) := by
      rw [show (b - a) / 2 = -((a - b) / 2) by ring, Real.sin_neg]
    have hc : Real.cos ((b - a) / 2) = Real.cos ((a - b) / 2) := by
      rw [show (b - a) / 2 = -((a - b) / 2) by ring, Real.cos_neg]
    rw [hs, hc]
    ring
  rw [h2]
  have h3 : Real.cos ((a + b) / 2) - Real.cos ((a - b) / 2) =
      -2 * Real.sin (a / 2) * Real.sin (b / 2) := by
    rw [Real.cos_sub_cos]
    have e1 : ((a + b) / 2 + (a - b) / 2) / 2 = a / 2 := by ring
    have e2 : ((a + b) / 2 - (a - b) / 2) / 2 = b / 2 := by ring
    rw [e1, e2]
  have h4 : 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) -
        2 * Real.sin ((a - b) / 2) * Real.cos ((a - b) / 2) =
      -4 * Real.sin ((a - b) / 2) * Real.sin (a / 2) * Real.sin (b / 2) := by
    have := congrArg (fun t => 2 * Real.sin ((a - b) / 2) * t) h3
    simp only [mul_sub] at this
    linarith [this]
  linarith [h4]

/-- From a base mark, the orientation determinant sees the circular
order of the other two marks: positive exactly when the third mark is
reached after the second, travelling positively. -/
theorem orient_exp_pos_of_lt {x : Circle} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 2 * π) :
    0 < orient (x : ℂ) ((x * Circle.exp a : Circle) : ℂ)
      ((x * Circle.exp b : Circle) : ℂ) := by
  have hrot : orient (x : ℂ) ((x * Circle.exp a : Circle) : ℂ)
        ((x * Circle.exp b : Circle) : ℂ) =
      orient 1 (Circle.exp a : ℂ) (Circle.exp b : ℂ) := by
    have h := orient_rotate (u := (x : ℂ)) (Circle.norm_coe x) 1
      (Circle.exp a : ℂ) (Circle.exp b : ℂ)
    simp only [mul_one, Circle.coe_mul] at h
    exact h
  rw [hrot, orient_one_exp_exp]
  have hsin1 : Real.sin ((a - b) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])
  have hsin2 : 0 < Real.sin (a / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
  have hsin3 : 0 < Real.sin (b / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hprod : 0 < Real.sin ((a - b) / 2) * Real.sin (a / 2) *
      Real.sin (b / 2) * (-4) :=
    mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsin1 hsin2) hsin3)
      (by norm_num)
  linarith [hprod]

theorem orient_exp_neg_of_lt {x : Circle} {a b : ℝ}
    (hb : 0 < b) (hba : b < a) (ha : a < 2 * π) :
    orient (x : ℂ) ((x * Circle.exp a : Circle) : ℂ)
      ((x * Circle.exp b : Circle) : ℂ) < 0 := by
  rw [orient_swap_right]
  have h := orient_exp_pos_of_lt (x := x) hb hba ha
  linarith

/-- Signed version: travelling in orientation `m = ±1`, the
orientation determinant has sign `m` when the third mark is reached
after the second. -/
theorem orient_exp_mul_pos {x : Circle} {m a b : ℝ}
    (hm : m = 1 ∨ m = -1) (ha : 0 < a) (hab : a < b) (hb : b < 2 * π) :
    0 < m * orient (x : ℂ) ((x * Circle.exp (m * a) : Circle) : ℂ)
      ((x * Circle.exp (m * b) : Circle) : ℂ) := by
  rcases hm with rfl | rfl
  · simpa using orient_exp_pos_of_lt ha hab hb
  · have e1 : Circle.exp (-1 * a) = Circle.exp (2 * π - a) := by
      rw [show (2 * π - a) = -a + 2 * π by ring, Circle.exp_add_two_pi]
      congr 1
      ring
    have e2 : Circle.exp (-1 * b) = Circle.exp (2 * π - b) := by
      rw [show (2 * π - b) = -b + 2 * π by ring, Circle.exp_add_two_pi]
      congr 1
      ring
    rw [e1, e2]
    have h := orient_exp_neg_of_lt (x := x) (a := 2 * π - a) (b := 2 * π - b)
      (by linarith [pi_pos]) (by linarith) (by linarith)
    simp only [neg_mul, one_mul]
    linarith

end OrientSigns

section Bridge

/-- Pair-level endpoint order sign: the same separation product as
`EndpointOrder.orderSign`, read directly off the four marks of a chord
pair.  Negative is interleaved (alternating) mark order. -/
def pairOrderSign (p : Band × Band) : ℝ :=
  orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (start p.2 : ℂ) *
    orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (endpoint p.2 : ℂ)

/-- Interleaved mark order for a chord pair. -/
def PairAlternating (p : Band × Band) : Prop := pairOrderSign p < 0

/-- Folded mark order for a chord pair. -/
def PairFolded (p : Band × Band) : Prop := 0 < pairOrderSign p

theorem cyclicMarks_pairAlternating {m : ℝ} (hm : m = 1 ∨ m = -1)
    {p : Band × Band} (h : CyclicMarks m p) : PairAlternating p := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum, ea, eb, ec, -⟩ := h
  have e1 : endpoint p.1 = start p.1 * Circle.exp (m * (a + b)) := by
    rw [eb, ea, mul_assoc, ← Circle.exp_add]
    congr 2
    ring
  have e2 : endpoint p.2 = start p.1 * Circle.exp (m * (a + b + c)) := by
    rw [ec, e1, mul_assoc, ← Circle.exp_add]
    congr 2
    ring
  have hlt1 : a + b < 2 * π := by linarith [pi_pos]
  have hlt2 : a + b + c < 2 * π := by linarith [pi_pos]
  have hpos : 0 < m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ)
      (endpoint p.2 : ℂ) := by
    rw [e1, e2]
    exact orient_exp_mul_pos hm (by linarith) (by linarith) hlt2
  have hneg : m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ)
      (start p.2 : ℂ) < 0 := by
    rw [e1, ea, orient_swap_right]
    have h := orient_exp_mul_pos (x := start p.1) hm ha (by linarith : a < a + b) hlt1
    simp only [mul_neg] at h ⊢
    linarith
  have hm2 : m * m = 1 := by rcases hm with rfl | rfl <;> norm_num
  unfold PairAlternating pairOrderSign
  have hprod : orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (start p.2 : ℂ) *
        orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (endpoint p.2 : ℂ) =
      (m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (start p.2 : ℂ)) *
        (m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (endpoint p.2 : ℂ)) := by
    have hmul : (m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (start p.2 : ℂ)) *
          (m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (endpoint p.2 : ℂ)) =
        (m * m) * (orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (start p.2 : ℂ) *
          orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (endpoint p.2 : ℂ)) := by ring
    rw [hm2, one_mul] at hmul
    exact hmul.symm
  rw [hprod]
  exact mul_neg_of_neg_of_pos hneg hpos

/-- Converse: interleaved mark order gives strict cyclic marks in one
of the two orientations.  Together with
`cyclicMarks_pairAlternating` this is the `CyclicMarks ⇔ Alternating`
bridge at pair level. -/
theorem pairAlternating_exists_cyclicMarks {p : Band × Band}
    (h : PairAlternating p) :
    ∃ m : ℝ, (m = 1 ∨ m = -1) ∧ CyclicMarks m p := by
  unfold PairAlternating pairOrderSign at h
  set s1 := start p.1 with hs1
  have hne : ∀ y : Circle, y ≠ s1 →
      ∃ t ∈ Ioo (0 : ℝ) (2 * π), y = s1 * Circle.exp t := by
    intro y hy
    have hdiv : y / s1 ≠ 1 := by
      intro hd
      apply hy
      have hmul := congrArg (fun z : Circle => z * s1) hd
      simpa [div_mul_cancel] using hmul
    obtain ⟨t, ht, e⟩ := positive_arg hdiv
    refine ⟨t, ht, ?_⟩
    rw [e]
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm s1 y, mul_assoc,
      mul_inv_cancel, mul_one]
  have hne1 : endpoint p.1 ≠ s1 := by
    intro he
    rw [he] at h
    simp [orient] at h
  have hne2 : start p.2 ≠ s1 := by
    intro he
    rw [he] at h
    simp [orient] at h
  have hne3 : endpoint p.2 ≠ s1 := by
    intro he
    rw [he] at h
    simp [orient] at h
  obtain ⟨v, hv, ev⟩ := hne _ hne1
  obtain ⟨u, hu, eu⟩ := hne _ hne2
  obtain ⟨w, hw, ew⟩ := hne _ hne3
  rw [ev, eu, ew] at h
  have hsign : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) (2 * π) → t ≠ v →
      (0 < orient (s1 : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
        ((s1 * Circle.exp t : Circle) : ℂ) ↔ v < t) := by
    intro t ht htv
    rcases lt_trichotomy v t with hlt | heq | hgt
    · exact ⟨fun _ => hlt, fun _ => orient_exp_pos_of_lt hv.1 hlt ht.2⟩
    · exact absurd heq.symm htv
    · constructor
      · intro hpos
        have hneg := orient_exp_neg_of_lt (x := s1) ht.1 hgt hv.2
        linarith
      · intro hlt
        linarith
  have huv : u ≠ v := by
    intro he
    rw [he] at h
    have hz : orient (s1 : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
        ((s1 * Circle.exp v : Circle) : ℂ) = 0 := by
      have hsw := orient_swap_right (s1 : ℂ)
        ((s1 * Circle.exp v : Circle) : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
      linarith
    rw [hz, zero_mul] at h
    exact lt_irrefl 0 h
  have hwv : w ≠ v := by
    intro he
    rw [he] at h
    have hz : orient (s1 : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
        ((s1 * Circle.exp v : Circle) : ℂ) = 0 := by
      have hsw := orient_swap_right (s1 : ℂ)
        ((s1 * Circle.exp v : Circle) : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
      linarith
    rw [hz, mul_zero] at h
    exact lt_irrefl 0 h
  have hprod : (v < u ∧ ¬ v < w) ∨ (¬ v < u ∧ v < w) := by
    by_cases h1 : v < u <;> by_cases h2 : v < w
    · have hp1 : 0 < orient (s1 : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
          ((s1 * Circle.exp u : Circle) : ℂ) := (hsign u hu huv).mpr h1
      have hp2 : 0 < orient (s1 : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
          ((s1 * Circle.exp w : Circle) : ℂ) := (hsign w hw hwv).mpr h2
      have := mul_pos hp1 hp2
      linarith
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · have hn1 : orient (s1 : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
          ((s1 * Circle.exp u : Circle) : ℂ) < 0 :=
        orient_exp_neg_of_lt hu.1 (lt_of_le_of_ne (le_of_not_gt h1) huv) hv.2
      have hn2 : orient (s1 : ℂ) ((s1 * Circle.exp v : Circle) : ℂ)
          ((s1 * Circle.exp w : Circle) : ℂ) < 0 :=
        orient_exp_neg_of_lt hw.1 (lt_of_le_of_ne (le_of_not_gt h2) hwv) hv.2
      have := mul_pos_of_neg_of_neg hn1 hn2
      linarith
  rcases hprod with ⟨hvu, hwv'⟩ | ⟨huv', hvw⟩
  · -- w < v < u : orientation m = -1
    have hwvlt : w < v := lt_of_le_of_ne (le_of_not_gt hwv') hwv
    refine ⟨-1, Or.inr rfl, 2 * π - u, u - v, v - w, w,
      by linarith [hu.2, pi_pos], by linarith, by linarith, hw.1, by ring, ?_, ?_, ?_, ?_⟩
    · rw [← hs1, eu]
      congr 1
      rw [show (-1 : ℝ) * (2 * π - u) = u - 2 * π by ring,
        Circle.exp_sub_two_pi]
    · rw [ev, eu, mul_assoc, ← Circle.exp_add]
      congr 2
      ring
    · rw [ew, ev, mul_assoc, ← Circle.exp_add]
      congr 2
      ring
    · rw [← hs1, ew, mul_assoc, ← Circle.exp_add]
      simp
  · -- u < v < w : orientation m = 1
    have huvlt : u < v := lt_of_le_of_ne (le_of_not_gt huv') huv
    refine ⟨1, Or.inl rfl, u, v - u, w - v, 2 * π - w,
      hu.1, by linarith, by linarith, by linarith [hw.2, pi_pos], by ring, ?_, ?_, ?_, ?_⟩
    · rw [← hs1, eu]; simp
    · rw [ev, eu, mul_assoc, ← Circle.exp_add]
      congr 2
      ring
    · rw [ew, ev, mul_assoc, ← Circle.exp_add]
      congr 2
      ring
    · rw [← hs1, ew, mul_assoc, ← Circle.exp_add]
      simp [show w + (2 * π - w) = 2 * π by ring]

/-- The bridge, as an iff. -/
theorem pairAlternating_iff_exists_cyclicMarks {p : Band × Band} :
    PairAlternating p ↔ ∃ m : ℝ, (m = 1 ∨ m = -1) ∧ CyclicMarks m p :=
  ⟨pairAlternating_exists_cyclicMarks,
    fun ⟨_, hm, h⟩ => cyclicMarks_pairAlternating hm h⟩

/-- Sign refinement: the second orient factor records the prescribed
orientation `m`.  `PairAlternating` alone does not determine `m`. -/
theorem cyclicMarks_orient_signs {m : ℝ} (hm : m = 1 ∨ m = -1)
    {p : Band × Band} (h : CyclicMarks m p) :
    m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ) (start p.2 : ℂ) < 0 ∧
      0 < m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ)
        (endpoint p.2 : ℂ) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum, ea, eb, ec, -⟩ := h
  have e1 : endpoint p.1 = start p.1 * Circle.exp (m * (a + b)) := by
    rw [eb, ea, mul_assoc, ← Circle.exp_add]
    congr 2
    ring
  have e2 : endpoint p.2 = start p.1 * Circle.exp (m * (a + b + c)) := by
    rw [ec, e1, mul_assoc, ← Circle.exp_add]
    congr 2
    ring
  have hlt1 : a + b < 2 * π := by linarith [pi_pos]
  have hlt2 : a + b + c < 2 * π := by linarith [pi_pos]
  constructor
  · rw [e1, ea, orient_swap_right]
    have hpos := orient_exp_mul_pos (x := start p.1) hm ha
      (by linarith : a < a + b) hlt1
    simp only [mul_neg]
    linarith
  · rw [e1, e2]
    exact orient_exp_mul_pos hm (by linarith) (by linarith) hlt2

/-- With the orientation sign prescribed, pair alternating gives
cyclic marks in exactly that orientation — the form needed downstream,
where `m` is a global prescribed orientation. -/
theorem pairAlternating_cyclicMarks_of_sign {m : ℝ} (hm : m = 1 ∨ m = -1)
    {p : Band × Band} (h : PairAlternating p)
    (hsign : 0 < m * orient (start p.1 : ℂ) (endpoint p.1 : ℂ)
      (endpoint p.2 : ℂ)) :
    CyclicMarks m p := by
  obtain ⟨m', hm', h'⟩ := pairAlternating_exists_cyclicMarks h
  have hsign' := (cyclicMarks_orient_signs hm' h').2
  have heq : m' = m := by
    rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
    · rfl
    · simp only [one_mul, neg_mul] at hsign hsign'
      linarith
    · simp only [one_mul, neg_mul] at hsign hsign'
      linarith
    · rfl
  rwa [heq] at h'


end Bridge

section CenteredBridge

variable {γ : Circle → ℂ}

/-- For a centered pair, the centered configuration's `orderSign` is
exactly the pair order sign.  Centeredness alone is the hypothesis:
perpendicularity and equal length are irrelevant to the sign identity,
they only buy `Config` membership. -/
theorem orderSign_centered_eq_pairOrderSign (hγ : Continuous γ)
    (hin : Function.Injective γ) {p : Band × Band}
    (hcent : twiceMid γ p.2 = twiceMid γ p.1) :
    orderSign hγ hin
        (twiceMid γ p.1 / 2, vector γ p.1 / 2, vector γ p.2 / 2) =
      pairOrderSign p := by
  have h1 : twiceMid γ p.1 / 2 + vector γ p.1 / 2 = γ (endpoint p.1) := by
    simp only [twiceMid, vector]
    ring
  have h2 : twiceMid γ p.1 / 2 - vector γ p.1 / 2 = γ (start p.1) := by
    simp only [twiceMid, vector, start]
    ring
  have h3 : twiceMid γ p.1 / 2 + vector γ p.2 / 2 = γ (endpoint p.2) := by
    rw [← hcent]
    simp only [twiceMid, vector]
    ring
  have h4 : twiceMid γ p.1 / 2 - vector γ p.2 / 2 = γ (start p.2) := by
    rw [← hcent]
    simp only [twiceMid, vector, start]
    ring
  unfold orderSign pairOrderSign
  simp only []
  rw [h1, h2, h3, h4, param_gamma, param_gamma, param_gamma, param_gamma,
    orient_swap_left (endpoint p.1 : ℂ) (start p.1 : ℂ) (endpoint p.2 : ℂ),
    orient_swap_left (endpoint p.1 : ℂ) (start p.1 : ℂ) (start p.2 : ℂ)]
  ring

/-- Under centeredness, centered `Alternating` is pair alternating,
hence strict cyclic marks in one orientation. -/
theorem alternating_centered_iff_pairAlternating (hγ : Continuous γ)
    (hin : Function.Injective γ) {p : Band × Band}
    (hcent : twiceMid γ p.2 = twiceMid γ p.1) :
    Alternating hγ hin
        (twiceMid γ p.1 / 2, vector γ p.1 / 2, vector γ p.2 / 2) ↔
      PairAlternating p := by
  unfold Alternating PairAlternating
  rw [orderSign_centered_eq_pairOrderSign hγ hin hcent]

/-- A centered perpendicular pair at positive common length `e` is a
`Config γ (e/2)` point of imbalance zero — a square — and its
alternating status is exactly its cyclic-marks status.  Note the
floor is `e/2`: `Config` floors half-diagonals. -/
theorem centered_perp_mem_config {p : Band × Band} {e : ℝ}
    (level : chordLength γ p.1 = e)
    (per : vector γ p.2 = Complex.I * vector γ p.1)
    (hcent : twiceMid γ p.2 = twiceMid γ p.1) :
    (twiceMid γ p.1 / 2, vector γ p.1 / 2, vector γ p.2 / 2) ∈
        SquarePeg.CenteredComponent.Config γ (e / 2) ∧
      SquarePeg.CenteredComponent.imbalance
        (twiceMid γ p.1 / 2, vector γ p.1 / 2, vector γ p.2 / 2) = 0 := by
  have hV : ‖vector γ p.1 / 2‖ = e / 2 := by
    rw [norm_div, vector_norm, level]
    norm_num
  have hW : vector γ p.2 / 2 = Complex.I * (vector γ p.1 / 2) := by
    rw [per]
    ring
  have h1 : twiceMid γ p.1 / 2 + vector γ p.1 / 2 = γ (endpoint p.1) := by
    simp only [twiceMid, vector]
    ring
  have h2 : twiceMid γ p.1 / 2 - vector γ p.1 / 2 = γ (start p.1) := by
    simp only [twiceMid, vector, start]
    ring
  have h3 : twiceMid γ p.1 / 2 + vector γ p.2 / 2 = γ (endpoint p.2) := by
    rw [← hcent]
    simp only [twiceMid, vector]
    ring
  have h4 : twiceMid γ p.1 / 2 - vector γ p.2 / 2 = γ (start p.2) := by
    rw [← hcent]
    simp only [twiceMid, vector, start]
    ring
  constructor
  · refine ⟨le_of_eq hV.symm, ?_, ⟨1, one_pos, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hW, norm_mul, Complex.norm_I, one_mul]
      exact le_of_eq hV.symm
    · rw [hW]
      simp
    · rw [h1]; exact ⟨endpoint p.1, rfl⟩
    · rw [h2]; exact ⟨start p.1, rfl⟩
    · rw [h3]; exact ⟨endpoint p.2, rfl⟩
    · rw [h4]; exact ⟨start p.2, rfl⟩
  · unfold SquarePeg.CenteredComponent.imbalance
    simp only []
    rw [hW, norm_mul, Complex.norm_I, one_mul, sub_self]

end CenteredBridge

section Confinement

/-- The two diagonals of a kite frame meet: segment `Z-V` to `Z+V`
against segment `Z+(w-i)V` to `Z+(w+i)V`.  Alternating endpoints on a
general Jordan curve do **not** imply this (concave quadrilateral at
`w = 2`); it is an extra hypothesis, available e.g. under convexity
or clean-chord assumptions. -/
def DiagonalsIntersect (Z V w : ℂ) : Prop :=
  (segment ℝ (Z - V) (Z + V) ∩
    segment ℝ (Z + (w - Complex.I) * V) (Z + (w + Complex.I) * V)).Nonempty

theorem mem_segment_frame {Z V x : ℂ} :
    x ∈ segment ℝ (Z - V) (Z + V) ↔
      ∃ s ∈ Icc (-1 : ℝ) 1, x = Z + (s : ℂ) * V := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨2 * θ - 1, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring

theorem mem_segment_frame_offset {Z V w x : ℂ} :
    x ∈ segment ℝ (Z + (w - Complex.I) * V) (Z + (w + Complex.I) * V) ↔
      ∃ t ∈ Icc (-1 : ℝ) 1, x = Z + (w + Complex.I * (t : ℂ)) * V := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨2 * θ - 1, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring

/-- Diagonal intersection is *equivalent* to the box bound on the
offset.  Confinement, where available, gives a bound, not exclusion. -/
theorem diagonalsIntersect_iff {Z V w : ℂ} (hV : V ≠ 0) :
    DiagonalsIntersect Z V w ↔ |w.re| ≤ 1 ∧ |w.im| ≤ 1 := by
  constructor
  · rintro ⟨x, hx1, hx2⟩
    rw [mem_segment_frame] at hx1
    rw [mem_segment_frame_offset] at hx2
    obtain ⟨s, hs, rfl⟩ := hx1
    obtain ⟨t, ht, heq⟩ := hx2
    have hcoef : (s : ℂ) = w + Complex.I * (t : ℂ) := by
      have h : ((s : ℂ) - (w + Complex.I * (t : ℂ))) * V = 0 := by
        have := heq
        linear_combination this
      rcases mul_eq_zero.mp h with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' hV
    have hre : w.re = s := by
      have := congrArg Complex.re hcoef
      simp at this
      linarith
    have him : w.im = -t := by
      have := congrArg Complex.im hcoef
      simp at this
      linarith
    constructor
    · rw [hre]
      exact abs_le.mpr ⟨hs.1, hs.2⟩
    · rw [him, abs_neg]
      exact abs_le.mpr ⟨ht.1, ht.2⟩
  · rintro ⟨hre, him⟩
    refine ⟨Z + (w.re : ℂ) * V, ?_, ?_⟩
    · rw [mem_segment_frame]
      exact ⟨w.re, abs_le.mp hre, rfl⟩
    · rw [mem_segment_frame_offset]
      refine ⟨-w.im, ⟨by linarith [(abs_le.mp him).2],
        by linarith [(abs_le.mp him).1]⟩, ?_⟩
      have hcoef : (w.re : ℂ) = w + Complex.I * (-(w.im : ℂ)) := by
        have h := Complex.re_add_im w
        linear_combination h
      rw [hcoef]
      push_cast
      ring

/-- Sector plus diagonal intersection confines the offset to a
compact part of the sector — it does not exclude it. -/
theorem sector_offset_bounds_of_diagonalsIntersect {Z V w : ℂ}
    (hV : V ≠ 0) (hsec : |w.im| < w.re)
    (hint : DiagonalsIntersect Z V w) :
    0 < w.re ∧ w.re ≤ 1 ∧ |w.im| < 1 ∧ ‖w‖ ^ 2 < 2 := by
  obtain ⟨hre, him⟩ := (diagonalsIntersect_iff hV).mp hint
  have hre1 : w.re ≤ 1 := (abs_le.mp hre).2
  have hre0 : 0 < w.re := lt_of_le_of_lt (abs_nonneg _) hsec
  have him1 : |w.im| < 1 := lt_of_lt_of_le hsec hre1
  refine ⟨hre0, hre1, him1, ?_⟩
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm]
  have h1 : w.re ^ 2 ≤ 1 := by
    have := abs_le.mp hre
    nlinarith [sq_nonneg w.re]
  have h2 : w.im ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact him1
  linarith

/-- Configuration-level counterexample to pointwise sector
exclusion: a sector offset with intersecting diagonals, four
distinct kite vertices, and `w ≠ 0`.  Any exclusion argument must
use more than sector + diagonal intersection at a single
configuration. -/
theorem sector_point_not_excluded :
    ∃ Z V w : ℂ, V ≠ 0 ∧ |w.im| < w.re ∧ DiagonalsIntersect Z V w ∧
      w ≠ 0 ∧ Z - V ≠ Z + (w - Complex.I) * V ∧
      Z - V ≠ Z + V ∧ Z - V ≠ Z + (w + Complex.I) * V ∧
      Z + (w - Complex.I) * V ≠ Z + V ∧
      Z + (w - Complex.I) * V ≠ Z + (w + Complex.I) * V ∧
      Z + V ≠ Z + (w + Complex.I) * V := by
  refine ⟨0, 1, ((1 / 2 : ℝ) : ℂ), one_ne_zero, by norm_num, ?_, by norm_num,
    by norm_num [Complex.ext_iff], by norm_num [Complex.ext_iff],
    by norm_num [Complex.ext_iff], by norm_num [Complex.ext_iff],
    by norm_num [Complex.ext_iff], by norm_num [Complex.ext_iff]⟩
  rw [diagonalsIntersect_iff one_ne_zero]
  constructor <;> norm_num [abs_of_nonneg]

end Confinement

section Payoff

variable {γ : Circle → ℂ} {K : Set Band} {S : Set (Band × Band)}

/-- Every point of a sector family is pair-alternating, by the bridge. -/
theorem sector_family_pairAlternating {m : ℝ} (hm : m = 1 ∨ m = -1)
    {U : Set (Band × Band)}
    (hU : ∀ p ∈ U, CyclicMarks m p ∧ |(offset γ p).im| < (offset γ p).re) :
    ∀ p ∈ U, PairAlternating p :=
  fun p hp => cyclicMarks_pairAlternating hm (hU p hp).1

/-- Route (1) payoff, exact form: a family of protected pairs with
arbitrarily small offsets forces a square at fixed scale.  The
smallness is the missing input; the sector sweep alone does not
supply it, and the protected gap forbids it under square exclusion. -/
theorem square_of_sector_small_offsets (hγ : Continuous γ)
    {e : ℝ} (he : 0 < e) {U : Set (Band × Band)}
    (hU : ∀ p ∈ U, p ∈ protectedPairs γ e)
    (small : ∀ η : ℝ, 0 < η → ∃ p ∈ U, ‖offset γ p‖ < η) :
    HasCenteredSquare (range γ) :=
  square_of_protected_small_offsets hγ he
    (fun η hη => by
      obtain ⟨p, hp, h⟩ := small η hη
      exact ⟨p, hU p hp, h⟩)

/-- A centered ordered pair on a perpendicular family is a square. -/
theorem square_of_centered_ordered {p : Band × Band}
    (per : vector γ p.2 = Complex.I * vector γ p.1)
    (hn : vector γ p.1 ≠ 0)
    (hcent : twiceMid γ p.2 = twiceMid γ p.1) :
    HasCenteredSquare (range γ) :=
  square_of_centered_diagonals
    (Q := γ (start p.1)) (M := γ (endpoint p.1))
    (C := γ (start p.2)) (B := γ (endpoint p.2))
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ hn per hcent

/-- Sector exclusion for a perpendicular family forces the centered
alternative, hence a square.  Exclusion is therefore at least as
strong as the square conclusion for this family. -/
theorem square_of_sector_exclusion (hs : Perpendicular γ K S)
    (hγ : Continuous γ) (hin : Function.Injective γ)
    (nonzero : ∀ p ∈ K, chordLength γ p ≠ 0)
    (hno : ∀ m : ℝ, ¬ ∃ U : Set (Band × Band), U ⊆ S ∧ IsConnected U ∧
      (∀ p ∈ U, CyclicMarks m p ∧ |(offset γ p).im| < (offset γ p).re) ∧
      ∀ k : ℝ, -1 < k → k < 1 → ∃ p ∈ U,
        (offset γ p).im = k * (offset γ p).re) :
    HasCenteredSquare (range γ) := by
  obtain ⟨m, -, h⟩ := hs.center_or_sector hγ hin nonzero
  rcases h with ⟨p, hp, -, hcent⟩ | hsec
  · exact square_of_centered_ordered (hs.2.2.2.1 p hp)
      (norm_pos_iff.mp (by
        rw [vector_norm]
        exact lt_of_le_of_ne (by unfold chordLength; exact dist_nonneg)
          (Ne.symm (nonzero _ (hs.2.2.1 hp).1))))
      hcent
  · exact absurd hsec (hno m)

/-- Contrapositive form on the exact carrier: under square
exclusion the sector alternative *must* occur.  Hence a general
sector-exclusion theorem for exact-carrier families would prove
Toeplitz; it cannot be a soft consequence of the dichotomy. -/
theorem sector_of_no_square (hγ : Continuous γ)
    (hin : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ (e m : ℝ) (K : Set Band) (S U : Set (Band × Band)),
      0 < e ∧ (m = 1 ∨ m = -1) ∧ Carrier K ∧
      (∀ q ∈ K, chordLength γ q = e) ∧ Perpendicular γ K S ∧
      U ⊆ S ∧ IsConnected U ∧
      (∀ p ∈ U, CyclicMarks m p ∧ |(offset γ p).im| < (offset γ p).re) ∧
      ∀ k : ℝ, -1 < k → k < 1 → ∃ p ∈ U,
        (offset γ p).im = k * (offset γ p).re := by
  obtain ⟨e, K, S, he, hk, level, hs⟩ := exact_perpendicular_carrier hγ hin
  obtain ⟨m, hm, h⟩ := hs.center_or_sector hγ hin
    (fun q hq => (level q hq).trans_ne he.ne')
  rcases h with ⟨p, hp, -, hcent⟩ | ⟨U, hsub, hconn, hgood, hsweep⟩
  · exfalso
    apply miss
    exact square_of_centered_ordered (hs.2.2.2.1 p hp)
      (norm_pos_iff.mp (by
        rw [vector_norm, level _ (hs.2.2.1 hp).1]
        exact he))
      hcent
  · exact ⟨e, m, K, S, U, he, hm, hk, level, hs, hsub, hconn, hgood, hsweep⟩

/-- Full confinement of a sector family under square exclusion,
assuming diagonal intersection at each point (an extra hypothesis,
not a consequence of alternating order on a Jordan curve):
offsets lie in a compact sector annulus `η ≤ ‖w‖`, `0 < re w ≤ 1`,
`‖w‖² < 2`.  No contradiction results; closing the proof needs an
input that breaks this annulus, e.g. arbitrarily small offsets
(route (1)) or a parity/degree argument. -/
theorem sector_family_confined (hγ : Continuous γ)
    (hs : Perpendicular γ K S) {e : ℝ} (he : 0 < e)
    (level : ∀ q ∈ K, chordLength γ q = e)
    (miss : ¬ HasCenteredSquare (range γ))
    {U : Set (Band × Band)} (hsub : U ⊆ S)
    (hsec : ∀ p ∈ U, |(offset γ p).im| < (offset γ p).re)
    (hint : ∀ p ∈ U, DiagonalsIntersect (twiceMid γ p.1 / 2)
      (vector γ p.1 / 2) (offset γ p)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ U, η ≤ ‖offset γ p‖ ∧
      0 < (offset γ p).re ∧ (offset γ p).re ≤ 1 ∧
      ‖offset γ p‖ ^ 2 < 2 := by
  obtain ⟨η, hη, hgap⟩ := protected_offset_gap hγ he miss
  refine ⟨η, hη, fun p hp => ?_⟩
  have hpS : p ∈ S := hsub hp
  have hprot : p ∈ protectedPairs γ e :=
    ⟨by rw [vector_norm, level _ (hs.2.2.1 hpS).1], hs.2.2.2.1 p hpS⟩
  have hV : vector γ p.1 / 2 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact norm_pos_iff.mp (by
      rw [vector_norm, level _ (hs.2.2.1 hpS).1]
      exact he)
  obtain ⟨hre0, hre1, -, hnorm⟩ :=
    sector_offset_bounds_of_diagonalsIntersect hV (hsec p hp) (hint p hp)
  exact ⟨hgap p hprot, hre0, hre1, hnorm⟩

end Payoff



section Realized

/-- **Sector exclusion is false**, even on an exact exchange carrier
of a smooth Jordan curve.  For `γ(w) = w + εw²`, `0 < 2‖ε‖ < 1`, the
antipodal carrier has length `2` and every perpendicular pair there
has offset of modulus exactly `2‖ε‖ > 0` (`antipodal_offset`), so the
centered alternative of `Perpendicular.center_or_sector` is
impossible and the sector alternative must occur — with constant
offset modulus along the whole slope sweep.  Hence no argument using
only the dichotomy hypotheses (equal length, perpendicularity, cyclic
order, sector sweep, confinement) can exclude the sector; a
proof must use global square exclusion across carriers/scales, as
the protected-gap and parity routes attempt. -/
theorem sector_realized_twoMode {ε : ℂ} (nz : ε ≠ 0)
    (small : 2 * ‖ε‖ < 1) :
    ∃ (m : ℝ) (K : Set Band) (S U : Set (Band × Band)),
      (m = 1 ∨ m = -1) ∧ Carrier K ∧
      (∀ q ∈ K, chordLength (twoMode ε) q = 2) ∧
      Perpendicular (twoMode ε) K S ∧
      U ⊆ S ∧ IsConnected U ∧
      (∀ p ∈ U, CyclicMarks m p ∧
        |(offset (twoMode ε) p).im| < (offset (twoMode ε) p).re ∧
        ‖offset (twoMode ε) p‖ = 2 * ‖ε‖) ∧
      ∀ k : ℝ, -1 < k → k < 1 → ∃ p ∈ U,
        (offset (twoMode ε) p).im = k * (offset (twoMode ε) p).re := by
  obtain ⟨hc, hin, K, hk, level, ⟨S, hs⟩, hanti⟩ := antipodal_offset nz small
  obtain ⟨m, hm, h⟩ := hs.center_or_sector hc hin
    (fun q hq => by rw [level q hq]; norm_num)
  rcases h with ⟨p, hp, -, hcent⟩ | ⟨U, hsub, hconn, hgood, hsweep⟩
  · exfalso
    exact (hanti p.1 (hs.2.2.1 hp).1 p.2 (hs.2.2.1 hp).2
      (hs.2.2.2.1 p hp)).2 hcent.symm
  · refine ⟨m, K, S, U, hm, hk, level, hs, hsub, hconn, ?_, hsweep⟩
    intro p hp
    have hpS : p ∈ S := hsub hp
    exact ⟨(hgood p hp).1, (hgood p hp).2,
      (hanti p.1 (hs.2.2.1 hpS).1 p.2 (hs.2.2.1 hpS).2
        (hs.2.2.2.1 p hpS)).1⟩

/-- The exclusion hypothesis of `square_of_sector_exclusion` fails
for the two-mode curve's exact carrier family. -/
theorem sector_exclusion_false_twoMode {ε : ℂ} (nz : ε ≠ 0)
    (small : 2 * ‖ε‖ < 1) :
    ∃ (K : Set Band) (S : Set (Band × Band)),
      Perpendicular (twoMode ε) K S ∧
      ¬ ∀ m : ℝ, ¬ ∃ U : Set (Band × Band), U ⊆ S ∧ IsConnected U ∧
        (∀ p ∈ U, CyclicMarks m p ∧
          |(offset (twoMode ε) p).im| < (offset (twoMode ε) p).re) ∧
        ∀ k : ℝ, -1 < k → k < 1 → ∃ p ∈ U,
          (offset (twoMode ε) p).im = k * (offset (twoMode ε) p).re := by
  obtain ⟨m, K, S, U, -, -, -, hs, hsub, hconn, hgood, hsweep⟩ :=
    sector_realized_twoMode nz small
  refine ⟨K, S, hs, fun hno => hno m ⟨U, hsub, hconn, ?_, hsweep⟩⟩
  exact fun p hp => ⟨(hgood p hp).1, (hgood p hp).2.1⟩

end Realized

end SquarePeg.Exchange
