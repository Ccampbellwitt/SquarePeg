import SquarePeg.ConformalEnergyLocalization
import SquarePeg.HugelmeyerHypothesis

open scoped BigOperators

namespace SquarePeg

/-! Exact finite algebra for moving-square area conservation and
conditional winding budgets. No assertion about arbitrary continuous
envelopes, their areas, or existence of limiting integrals is made here. -/

/-- Oriented determinant in the plane. -/
def envelopeDet (p q : ℝ × ℝ) : ℝ := p.1*q.2-p.2*q.1

/-- Squared Euclidean norm. -/
def envelopeNormSq (p : ℝ × ℝ) : ℝ := p.1^2+p.2^2

/-- Signed area of the strip with ordered boundary a0,a1,b1,b0. -/
noncomputable def envelopeStripArea (a0 a1 b0 b1 : ℝ × ℝ) : ℝ :=
  (envelopeDet a0 a1 + envelopeDet a1 b1 +
    envelopeDet b1 b0 + envelopeDet b0 a0)/2

/-- Exact shoelace identity for one sampled square motion. -/
theorem envelope_strip_area_difference (a0 a1 w0 w1 : ℝ × ℝ) :
    envelopeStripArea (a0+quarterTurn w0) (a1+quarterTurn w1)
      (a0+w0+quarterTurn w0) (a1+w1+quarterTurn w1) -
      envelopeStripArea a0 a1 (a0+w0) (a1+w1) =
        (envelopeNormSq w0-envelopeNormSq w1)/2 := by
  rcases a0 with ⟨x0,y0⟩
  rcases a1 with ⟨x1,y1⟩
  rcases w0 with ⟨u0,v0⟩
  rcases w1 with ⟨u1,v1⟩
  simp only [envelopeStripArea, envelopeDet, envelopeNormSq,
    quarterTurn, Prod.mk_add_mk]
  ring

/-- Telescoping finite identity, with no regularity assumption on the samples. -/
theorem envelope_sampled_area_conservation (a w : ℕ → ℝ × ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      (envelopeStripArea
        (a k+quarterTurn (w k)) (a (k+1)+quarterTurn (w (k+1)))
        (a k+w k+quarterTurn (w k))
        (a (k+1)+w (k+1)+quarterTurn (w (k+1))) -
        envelopeStripArea (a k) (a (k+1))
          (a k+w k) (a (k+1)+w (k+1)))) =
      (envelopeNormSq (w 0)-envelopeNormSq (w n))/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, envelope_strip_area_difference]
    ring

/-- Finite conservation gives a quantitative endpoint error bound. -/
theorem envelope_endpoint_area_budget (A B x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : B-A=(x-y)/2) :
    |B-A| ≤ (x+y)/2 := by
  apply abs_le.mpr
  constructor <;> linarith

/-- If integrated signed winding misses area D, then excess interior
multiplicity and exterior positive mass must pay for it.
The integral upper bound is a hypothesis, not a geometric conclusion. -/
theorem envelope_missing_area_budget (A Ar D M L : ℝ)
    (h : Ar ≤ A-D+M+L) :
    D-(A-Ar) ≤ M+L := by
  linarith

/-- Scalar Cauchy product with an exceptional-set size O(d*w²*E/c²)
and derivative energy O(E/d); the scale factors cancel. -/
theorem envelope_exception_variation_sq (V m Q d w E c : ℝ)
    (hd : 0 < d) (hc : 0 < c) (hQ : 0 ≤ Q) (hw : 0 ≤ w)
    (hE : 0 ≤ E) (hV : V^2 ≤ m*Q)
    (hm : m*c^2 ≤ d*w^2*E) (hder : d*Q ≤ E) :
    V^2*c^2 ≤ w^2*E^2 := by
  have h1 := mul_le_mul_of_nonneg_right hV (sq_nonneg c)
  have h2 := mul_le_mul_of_nonneg_right hm hQ
  have h3 := mul_le_mul_of_nonneg_left hder (mul_nonneg (sq_nonneg w) hE)
  calc
    V^2*c^2 ≤ (m*Q)*c^2 := h1
    _ = (m*c^2)*Q := by ring
    _ ≤ (d*w^2*E)*Q := h2
    _ = (w^2*E)*(d*Q) := by ring
    _ ≤ (w^2*E)*E := h3
    _ = w^2*E^2 := by ring

/-- Passage from unnormalized variation to angular variation requires
a positive separation from the zero of the completion map. -/
theorem envelope_normalized_variation (V W m : ℝ)
    (hm : 0 < m) (h : W*m ≤ V) :
    W ≤ V/m := (le_div_iff₀ hm).2 h

/-- The winding outside a bad set remains large if its bad-set
contribution is small and the total winding is bounded below. -/
theorem envelope_good_charge_lower (T B G c e : ℝ)
    (h : T=B+G) (ht : c ≤ |T|) (hb : |B| ≤ e) :
    c-e ≤ |G| := by
  have htri : |B+G| ≤ |B|+|G| := abs_add _ _
  rw [h] at ht
  linarith

end SquarePeg
