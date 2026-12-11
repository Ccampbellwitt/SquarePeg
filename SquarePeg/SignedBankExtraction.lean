import SquarePeg.AngularGateTranslatedGraph
import SquarePeg.InterleavedWindingExtraction

namespace SquarePeg

/-! Scalar and finite packing certificates for signed-bank extraction.
The excursion topology, Rifford theorem, compactness and Miranda applications
are paper-level; these declarations do not formalize the global extraction. -/

/-- A signed surplus supplies at least that many same-sign excursions. -/
theorem signedBank_majority (p n w : ℤ)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hw : w=p-n) :
    w ≤ p ∧ -w ≤ n := by
  constructor <;> omega

/-- A return consumes a distinct opposite passage. -/
theorem signedBank_through_surplus (incoming returning outgoing through : ℤ)
    (h : incoming=returning+through) (hc : returning ≤ outgoing) :
    incoming-outgoing ≤ through := by omega

/-- Square-free cap-exclusion inequality in endpoint-height coordinates. -/
theorem signedBank_gap_rigidity (W e₀ e₁ C : ℝ)
    (hC : 0 ≤ C) (h : W ≤ C*max e₀ e₁)
    (h₀ : 0 ≤ e₀) (h₁ : 0 ≤ e₁) :
    W ≤ C*(e₀+e₁) := by
  have hm : max e₀ e₁ ≤ e₀+e₁ := max_le (by linarith) (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_left hm hC)

/-- Exact telescoping of normalized area labels on ordered sheets. -/
theorem signedBank_area_increment (a b c A s t : ℝ)
    (h₁ : b-a=A*s) (h₂ : c-b=A*t) :
    c-a=A*(s+t) := by nlinarith only [h₁,h₂]

/-- Connector square equations, written in the cyclic order A,B,C,D. -/
theorem signedBank_connector_coordinates (p q u v : ℝ) :
    (p+v-(p-u+v))^2+(q-u-(q-u-v))^2 =
      (p-(p+v))^2+(q-(q-u))^2 ∧
    (p+v-(p-u+v))*(p-(p+v))+
      (q-u-(q-u-v))*(q-(q-u))=0 ∧
    (p-u+v)+p=(p+v)+(p-u) ∧
    (q-u-v)+q=(q-u)+(q-v) := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- At a low connector endpoint the third contact residual is positive. -/
theorem signedBank_connector_low (b d a q q₀ α β y e δ : ℝ)
    (ha : |a-(b+d-q₀)| ≤ δ) (hα : |α| ≤ 2*e)
    (hβ : |β| ≤ 2*e) (hy : |y-a| ≤ e)
    (hq : δ+5*e < q₀-q) :
    0 < b+d-q-α-β-y := by
  have ha' := (abs_le.mp ha).2
  have hα' := (abs_le.mp hα).2
  have hβ' := (abs_le.mp hβ).2
  have hy' := (abs_le.mp hy).2
  linarith

/-- At a high connector endpoint the third contact residual is negative. -/
theorem signedBank_connector_high (b d a q q₀ α β y e δ : ℝ)
    (ha : |a-(b+d-q₀)| ≤ δ) (hα : |α| ≤ 2*e)
    (hβ : |β| ≤ 2*e) (hy : |y-a| ≤ e)
    (hq : δ+5*e < q-q₀) :
    b+d-q-α-β-y < 0 := by
  have ha' := (abs_le.mp ha).1
  have hα' := (abs_le.mp hα).1
  have hβ' := (abs_le.mp hβ).1
  have hy' := (abs_le.mp hy).1
  linarith

/-- Horizontal padding for the three candidate contacts. -/
theorem signedBank_connector_padding (p q b d α β r s H m e δ L : ℝ)
    (hp : -r ≤ p ∧ p ≤ s) (hq : m ≤ q ∧ q ≤ H-m)
    (hb : H-δ ≤ b ∧ b ≤ H) (hd : 0 ≤ d ∧ d ≤ δ)
    (hα : |α| ≤ 2*e) (hβ : |β| ≤ 2*e)
    (hm : r+δ+2*e < m) (hr : 0 ≤ r)
    (hL : s+H+4*e < L) :
    let u := q-b+α
    let v := q-d+β
    0 < p+v ∧ p+v < L ∧ 0 < p-u ∧ p-u < L ∧
      0 < p-u+v ∧ p-u+v < L := by
  dsimp
  have ha := abs_le.mp hα
  have hb' := abs_le.mp hβ
  have he : 0 ≤ e := by linarith [ha.1,ha.2]
  have hq0 : 0 < m := by linarith [hd.1,hd.2]
  have hu : q-b+α < 0 := by linarith [hq.2,hb.1,ha.2]
  have hv : 0 < q-d+β := by linarith [hq.1,hd.2,hb'.1]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith [hp.1,hp.2,hq.1,hq.2,hb.1,hb.2,hd.1,hd.2,ha.1,ha.2,hb'.1,hb'.2]

/-- Normalized aggregate endpoint and strip-area budgets. -/
theorem signedBank_cost_budget (E₀ E₁ A D h : ℝ)
    (hD : 0 < D) (hh : 0 < h)
    (h₀ : E₀ ≤ D) (h₁ : E₁ ≤ D) (hA : A ≤ D*h) :
    (E₀+E₁)/D + A/(D*h) ≤ 3 := by
  have hsum : (E₀+E₁)/D ≤ 2 := (div_le_iff₀ hD).2 (by linarith)
  have har : A/(D*h) ≤ 1 := (div_le_iff₀ (mul_pos hD hh)).2 (by linarith)
  linarith

/-- A set of expensive strips cannot have more than half the total count. -/
theorem signedBank_bad_count (n : ℕ) (costs : Fin n → ℝ) (N : ℝ)
    (hN : 1 < N) (hc : ∀ j, 6/(N-1) ≤ costs j)
    (ht : ∑ j, costs j ≤ 3) :
    2*(n:ℝ) ≤ N-1 := by
  have h := annular_disjoint_energy_budget n costs (6/(N-1)) 3 hc ht
  rw [← mul_div_assoc] at h
  have h' := (div_le_iff₀ (show 0 < N-1 by linarith)).1 h
  linarith

/-- Relative strip bounds from a strong height-weighted winding witness. -/
theorem signedBank_relative_gaps (D h N K e A : ℝ)
    (hD : 0 < D) (hh : 0 < h) (hN : 1 < N) (hK : 0 < K)
    (hw : K*D < h*(N-1))
    (he : e*(N-1) ≤ 6*D) (hA : A*(N-1) ≤ 6*D*h) :
    K*e < 6*h ∧ K*A < 6*h^2 := by
  have hmul := mul_lt_mul_of_pos_left hw (show (0:ℝ) < 6 by norm_num)
  have hmulA := mul_lt_mul_of_pos_right hmul hh
  have heK := mul_le_mul_of_nonneg_left he hK.le
  have hAK := mul_le_mul_of_nonneg_left hA hK.le
  have he' : (K*e)*(N-1) < (6*h)*(N-1) := by nlinarith only [hmul,heK]
  have hA' : (K*A)*(N-1) < (6*h^2)*(N-1) := by nlinarith only [hmulA,hAK]
  have hn : 0 ≤ N-1 := by linarith
  constructor
  · by_contra hn'
    have hh' : 6*h ≤ K*e := le_of_not_gt hn'
    exact (not_le_of_gt he') (mul_le_mul_of_nonneg_right hh' hn)
  · by_contra hn'
    have hh' : 6*h^2 ≤ K*A := le_of_not_gt hn'
    exact (not_le_of_gt hA') (mul_le_mul_of_nonneg_right hh' hn)

/-- A logarithmic band carrying at most half of the total mass leaves a
positive mass in the complementary thin layer. -/
theorem signedBank_thin_layer_mass (c total outside inside : ℝ)
    (hc : 0 < c) (ht : c ≤ total) (hs : total=outside+inside)
    (ho : outside ≤ c/2) :
    c/2 ≤ inside := by linarith

end SquarePeg
