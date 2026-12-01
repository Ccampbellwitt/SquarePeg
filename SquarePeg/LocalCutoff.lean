import SquarePeg.SecantNoncollapse

namespace SquarePeg

def cutoffDefect (f g L : ℝ → ℝ) (a : ℝ) : ℝ :=
  f (a+L a)-L a-g (a+L a+f (a+L a)-f a)

theorem local_positive_cutoff (F G g L : ℝ → ℝ) (e K J A : ℝ)
    (he : 0 ≤ e) (he1 : e < 1) (hA : 0 < A)
    (hf : ∀ x y, |(F x-G x)-(F y-G y)| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|)
    (hG : ∀ x y, |G x-G y| ≤ J*|x-y|)
    (hmonoF : ∀ x y z, x < y → y < z →
      secantSlope F x y ≤ secantSlope F y z)
    (hmonoG : ∀ x y z, x < y → y < z →
      secantSlope G x y ≤ secantSlope G y z)
    (h0 : L 0 = 0) (hc : Continuous L)
    (hpos : ∀ x, 0 < x → 0 < L x)
    (hcontact : ∀ x, 0 < x →
      contactOperator (fun y => F y-G y) g x (L x)=L x) :
    ∃ x, 0 < x ∧ x < A ∧
      0 < cutoffDefect (fun y => F y-G y) g L x := by
  by_contra! hn
  obtain ⟨a,ha0,hap,hpred,halim⟩ :=
    predecessor_sequence L (A/2) (by linarith) h0 hc hpos
  have hdec : ∀ n, a (n+1) < a n := by
    intro n
    have hp := hpos _ (hap (n+1))
    linarith [hpred n]
  have hab : ∀ n, a n < A := by
    intro n
    induction n with
    | zero => rw [ha0]; linarith
    | succ n ih => exact (hdec n).trans ih
  let f : ℝ → ℝ := fun x => F x-G x
  let w : ℕ → ℝ := fun n => L (a (n+1))
  have hw : ∀ n, 0 < w n := fun n => hpos _ (hap (n+1))
  have hlim : Filter.Tendsto w Filter.atTop (nhds 0) := by
    have ht := (hc.continuousAt.tendsto.comp halim).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [w,h0,Function.comp_def] using ht
  have hden : ∀ n, a n-a (n+1)=w n := by
    intro n
    dsimp [w]
    linarith [hpred n]
  have hs : ∀ n, |secantSlope f (a (n+1)) (a n)| ≤ e := by
    intro n
    unfold secantSlope
    rw [abs_div, abs_of_pos (sub_pos.mpr (hdec n))]
    apply (div_le_iff₀ (sub_pos.mpr (hdec n))).2
    have hh := hf (a n) (a (n+1))
    rw [abs_of_pos (sub_pos.mpr (hdec n))] at hh
    exact hh
  have hmul : ∀ n, secantSlope f (a (n+1)) (a n)*w n =
      f (a n)-f (a (n+1)) := by
    intro n
    rw [← hden n]
    exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (hdec n)))
  have hp : 0 < 1-e^2 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  apply ordered_secant_noncollapse F G a w (e/(1-e^2)) K J
    (div_nonneg he hp.le) hw hdec hF hG hmonoF hmonoG _ hlim
  intro n
  let s := secantSlope f (a (n+2)) (a (n+1))
  let t := secantSlope f (a (n+1)) (a n)
  have hd : f (a (n+1))-w (n+1)-g (a (n+1)+s*w (n+1)) ≤ 0 := by
    have hh := hn (a (n+2)) (hap _) (hab _)
    unfold cutoffDefect at hh
    dsimp [s]
    rw [hmul (n+1)]
    change f (a (n+2)+L (a (n+2)))-L (a (n+2))-
      g (a (n+2)+L (a (n+2))+f (a (n+2)+L (a (n+2)))-f (a (n+2))) ≤ 0 at hh
    rw [hpred (n+1)] at hh
    simpa [w,add_sub_assoc] using hh
  have hk : w n=f (a (n+1))-g (a (n+1)+t*w n) := by
    have hh := hcontact (a (n+1)) (hap _)
    unfold contactOperator at hh
    change f (a (n+1))-g (a (n+1)+f (a (n+1)+L (a (n+1)))-f (a (n+1)))=L (a (n+1)) at hh
    rw [hpred n] at hh
    dsimp [t]
    rw [hmul n]
    simpa [w,add_sub_assoc] using hh.symm
  obtain ⟨m,hm,hmsec⟩ := bounded_secant g
    (a (n+1)+s*w (n+1)) (a (n+1)+t*w n) e he hg
  have hr : w n*(1+m*t) ≤ w (n+1)*(1+m*s) := by
    nlinarith only [hd,hk,hmsec]
  exact signed_contact_ratio_bound (w n) (w (n+1)) m t s e
    he he1 (hw _) hm (hs n) hr

end SquarePeg


namespace SquarePeg

/-- If successive level widths shrink by a factor four, their
dyadically weighted values shrink by a factor two. -/
theorem spiral_level_weight_decay (l : ℕ → ℝ)
    (h : ∀ n, l (n+1) ≤ l n / 4) (n : ℕ) :
    (2:ℝ)^n * l n ≤ (1/2:ℝ)^n * l 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ (2:ℝ)^n := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h n) hp
    nlinarith only [h1,ih]

/-- Consequently the finite partial weighted-width budgets
remain bounded under uniform quarter decay. -/
theorem spiral_level_weight_budget (l : ℕ → ℝ)
    (h0 : 0 ≤ l 0) (h : ∀ n, l (n+1) ≤ l n / 4) (N : ℕ) :
    (∑ n ∈ Finset.range N, (2:ℝ)^n*l n) ≤ 2*l 0 := by
  have hs : ∀ k : ℕ, (∑ n ∈ Finset.range k, (1/2:ℝ)^n*l 0) =
      2*l 0*(1-(1/2:ℝ)^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      ring
  calc
    _ ≤ ∑ n ∈ Finset.range N, (1/2:ℝ)^n*l 0 :=
      Finset.sum_le_sum (fun n _ => spiral_level_weight_decay l h n)
    _ = 2*l 0*(1-(1/2:ℝ)^N) := hs N
    _ ≤ 2*l 0 := by
      have hp := mul_nonneg h0 (pow_nonneg (show 0 ≤ (1/2:ℝ) by norm_num) N)
      nlinarith only [hp]

/-- A plateau on one endpoint makes the mean-offset vary
with the middle sample, even at fixed opposite difference. -/
theorem spiral_plateau_balance (left mid flat a : ℝ)
    (h : (left-flat)/2=a) :
    (left+flat)/2-mid=a+flat-mid := by linarith only [h]

theorem spiral_plateau_balance_strict (a flat x y : ℝ) (h : y<x) :
    a+flat-x < a+flat-y := by linarith

/-- Positive margin from the inner level gives room for
the local square offsets. -/
theorem spiral_level_window_margin (e l t u v : ℝ)
    (hl : 0 < l) (he : l/4 ≤ e)
    (ht : -1/4 < t)
    (hoff : |u|+|v| < t+1/4) :
    0 < e+l*t ∧ l^2*(u^2+v^2)<(e+l*t)^2 := by
  have hp : 0 < l*(t+1/4) := mul_pos hl (by linarith)
  have hm : l*(t+1/4) ≤ e+l*t := by linarith only [he]
  have hu : 0 ≤ |u|+|v| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hlt := mul_lt_mul_of_pos_left hoff hl
  have hsq := mul_pos (sub_pos.mpr (show l*(|u|+|v|)<e+l*t by linarith only [hlt,hm]))
    (show 0 < e+l*t+l*(|u|+|v|) by nlinarith [mul_nonneg hl.le hu])
  have hcross := mul_nonneg (sq_nonneg l) (mul_nonneg (abs_nonneg u) (abs_nonneg v))
  constructor
  · linarith only [hp,hm]
  · nlinarith only [hsq,hcross,sq_abs u,sq_abs v,
      congrArg (fun x : ℝ => l^2*x) (sq_abs u),
      congrArg (fun x : ℝ => l^2*x) (sq_abs v)]

end SquarePeg


namespace SquarePeg

/-- Off-diagonal quadratic coefficient after the opposite-pair
linear map is inverted; the positive denominator is suppressed. -/
theorem quarter_phase_cross_coefficient (k b d : ℝ) :
    (2*k-d)*(2*k*b)-2*b*(k^2-b^2) =
      2*b*(k^2-k*d+b^2) := by ring

/-- At a nonzero extremum of the periodic logarithmic slope,
the cross coefficient cannot vanish. -/
theorem quarter_phase_extremum_nonzero (k b : ℝ)
    (hk : 0 < k) (hb : b ≠ 0) :
    2*b*(k^2+b^2) ≠ 0 := by
  have h : 0 < k^2+b^2 := by nlinarith [sq_pos_of_pos hk, sq_nonneg b]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hb) (ne_of_gt h)

/-- Two symmetric test directions distinguish quadratic forms
with different mixed coefficients. -/
theorem quarter_phase_quadratic_distinguish (a b c d e f : ℝ)
    (h : b ≠ e) :
    a+2*b+c ≠ d+2*e+f ∨
      a-2*b+c ≠ d-2*e+f := by
  by_contra! hn
  apply h
  linarith only [hn.1,hn.2]

end SquarePeg


namespace SquarePeg

/-- On small square-center boxes the radial first-harmonic margin
dominates a Lipschitz angular perturbation when L < 2p. This is
the denominator-cleared scalar inequality used in the paper. -/
theorem nonsmooth_phase_face_margin (p L h : ℝ)
    (hp : 0 < p) (hL : 0 ≤ L) (hh : 0 < h) (hh1 : h < 1)
    (hsmall : (2*p+2*L)*h < 2*p-L) :
    L*h/(1-h) < 2*p*h/(1+2*h^2) := by
  have hd1 : 0 < 1-h := by linarith
  have hd2 : 0 < 1+2*h^2 := by positivity
  have hh2 : h^2 ≤ h := by
    nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hh1.le)]
  have hmul := mul_le_mul_of_nonneg_left hh2 hL
  have hc : L*(1+2*h^2) < 2*p*(1-h) := by
    nlinarith only [hsmall,hmul]
  apply (div_lt_div_iff₀ hd1 hd2).2
  have hm := mul_lt_mul_of_pos_right hc hh
  nlinarith only [hm]

/-- The sign gap of a centered alternating harmonic is robust
against a bounded perturbation of all four samples. -/
theorem nonsmooth_phase_alternating_error (a b c d E : ℝ)
    (ha : |a| ≤ E) (hb : |b| ≤ E)
    (hc : |c| ≤ E) (hd : |d| ≤ E) :
    |(a-b+c-d)/4| ≤ E := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  obtain ⟨hc1,hc2⟩ := abs_le.mp hc
  obtain ⟨hd1,hd2⟩ := abs_le.mp hd
  apply abs_le.mpr
  constructor <;> linarith

/-- Perturbing a strict residual by less than its face margin
cannot reverse its sign. -/
theorem nonsmooth_phase_strict_margin (x e m : ℝ)
    (hm : 0 < m) (he : |e| < m) :
    (m ≤ x → 0 < x+e) ∧ (x ≤ -m → x+e < 0) := by
  obtain ⟨hel,heu⟩ := abs_lt.mp he
  constructor <;> intro hx <;> linarith

end SquarePeg


namespace SquarePeg

/-- Two translated connector intervals overlap whenever their
starting points differ by less than both interval widths. -/
theorem coil_sweep_intervals_overlap (a b u v d : ℝ)
    (hd : 0 < d) (hu : d ≤ u-a) (hv : d ≤ v-b)
    (hab : |a-b| < d) :
    a < v ∧ b < u := by
  obtain ⟨hl,hh⟩ := abs_lt.mp hab
  constructor <;> linarith only [hu,hv,hl,hh]

/-- A finite block of translated intervals with nonzero drift
can exceed one lattice cell even if each interval is shorter. -/
theorem coil_sweep_positive_span (mesh drift n : ℝ)
    (hm : 0 < mesh) (hd : 0 < drift)
    (hn : 2 < n * drift) :
    mesh < n*drift*mesh := by
  have h := mul_pos (show 0 < n * drift - 1 by linarith only [hn]) hm
  nlinarith only [h]

/-- Removing an integer lattice step does not change membership. -/
theorem coil_sweep_lattice_translation (base mesh y : ℝ) (m j : ℤ)
    (hy : y-(m:ℝ)*mesh=base+(j:ℝ)*mesh) :
    y=base+((j+m:ℤ):ℝ)*mesh := by
  push_cast
  linarith only [hy]

/-- A small nonzero slope discrepancy provides a drift strictly
shorter than the connector interval. -/
theorem coil_sweep_small_slope_discrepancy (q r inner : ℝ)
    (hq : 0 < q) (hi : 0 < inner) (hr : 0 < r)
    (h : |r-q| * inner < r*q) :
    |r/q-1| < r/inner := by
  have he : r/q-1=(r-q)/q := by field_simp [ne_of_gt hq]
  rw [he,abs_div,abs_of_pos hq]
  exact (div_lt_div_iff₀ hq hi).2 h

end SquarePeg


namespace SquarePeg

/-- The reverse triangle inequality for two distances, supplied
as a scalar hypothesis, controls their squared imbalance by
the connecting chord times the maximum distance to the pivot. -/
theorem semicircle_squared_chord_product (a b d q : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (had : a ≤ d) (hbd : b ≤ d) (hab : |a-b| ≤ q) :
    |a^2-b^2| ≤ 2*d*q := by
  have hs : 0 ≤ a+b := add_nonneg ha hb
  have hd : a+b ≤ 2*d := by linarith only [had,hbd]
  rw [show a^2-b^2=(a-b)*(a+b) by ring, abs_mul, abs_of_nonneg hs]
  calc
    |a-b| * (a+b) ≤ q*(a+b) := mul_le_mul_of_nonneg_right hab hs
    _ ≤ q*(2*d) := mul_le_mul_of_nonneg_left hd hq
    _ = 2*d*q := by ring

/-- Outside the relative near-return region, the squared
imbalance is controlled solely by the squared connecting chord. -/
theorem semicircle_nonreturn_imbalance (D d q k : ℝ)
    (hk : 0 < k) (hq : 0 ≤ q)
    (hD : |D| ≤ 2*d*q) (hgap : k*d ≤ q) :
    |D| ≤ 2*q^2/k := by
  apply (le_div_iff₀ hk).2
  have h1 := mul_le_mul_of_nonneg_right hD (le_of_lt hk)
  have h2 := mul_le_mul_of_nonneg_right hgap (show 0 ≤ 2*q by positivity)
  nlinarith only [h1,h2]

/-- The energy-weighted logarithmic angular span estimate,
with its analytic Cauchy--Schwarz inequality as hypothesis. -/
theorem semicircle_energy_log_span (c d E L : ℝ)
    (hd : 0 < d) (hE : 0 < E)
    (h : c^2 ≤ (2/Real.pi)*d^2*E*L) :
    Real.pi*c^2/(2*d^2*E) ≤ L := by
  have hp : 0 < Real.pi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hp)
  have heq : Real.pi*((2/Real.pi)*d^2*E*L)=2*d^2*E*L := by
    field_simp [ne_of_gt hp]
  rw [heq] at h1
  apply (div_le_iff₀ (show 0 < 2*d^2*E by positivity)).2
  simpa [mul_assoc, mul_left_comm, mul_comm] using h1

end SquarePeg


namespace SquarePeg

/-- Boundary connectors of small diameter can be absorbed
into the geometric budget for a pair of crosscuts even if
their lengths are not finite. -/
theorem finite_band_crosscut_absorb (d L T B : ℝ)
    (h : d ≤ L+T+2*B) (hB : B ≤ d/4) :
    d ≤ 2*(L+T) := by
  linarith only [h,hB]

/-- On a band with small boundary connectors, the original
crosscut and an independently chosen opposite crosscut control
the squared chord imbalance. -/
theorem finite_band_crosscut_product (D d q L T B : ℝ)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hqL : q ≤ L) (hD : |D| ≤ 2*d*q)
    (h : d ≤ L+T+2*B) (hB : B ≤ d/4) :
    |D| ≤ 4*(L^2+L*T) := by
  have hd := finite_band_crosscut_absorb d L T B h hB
  have h1 := mul_le_mul_of_nonneg_right hd hq
  have h2 := mul_le_mul_of_nonneg_left hqL (add_nonneg hL hT)
  nlinarith only [hD,h1,h2]

/-- The affine opposite semicircle family has a constant
geometric-mean endpoint expansion, independently of the
derivatives of the original welding. -/
theorem finite_band_jacobian_algebra (A B : ℝ) :
    ((A+B)/2)^2-((B-A)/2)^2=A*B := by ring

/-- A strictly positive finite-band expansion lower bound
allows a finite energy budget to bound a selected length. -/
theorem finite_band_energy_budget (L E k : ℝ)
    (hk : 0 < k) (h : k*L^2 ≤ 2*Real.pi*E) :
    L^2 ≤ 2*Real.pi*E/k := by
  apply (le_div_iff₀ hk).2
  simpa [mul_comm] using h

/-- With a narrow original crosscut and small boundary-band
oscillation, the opposite cut cannot be short. -/
theorem finite_band_opposite_lower (d L T B eps : ℝ)
    (hd : 0 < d) (h : d ≤ L+T+2*B)
    (hL : L ≤ eps*d) (hB : B ≤ d/4) :
    1/2-eps ≤ T/d := by
  apply (le_div_iff₀ hd).2
  nlinarith only [h,hL,hB]

end SquarePeg


namespace SquarePeg

/-- The imaginary part of the squared complex center-radius
product factors through the two orthogonal projections. -/
theorem thin_coil_center_projection_factor (x y a b : ℝ) :
    (2*x*y)*(a^2-b^2)-(x^2-y^2)*(2*a*b) =
      2*(x*a+y*b)*(y*a-x*b) := by ring

/-- A vanishing imaginary product forces one opposite pair
of square vertices to have equal squared distances to zero. -/
theorem thin_coil_equal_radius_pair (x y a b : ℝ)
    (h : (2*x*y)*(a^2-b^2)-(x^2-y^2)*(2*a*b)=0) :
    (x+a)^2+(y+b)^2=(x-a)^2+(y-b)^2 ∨
      (x-b)^2+(y+a)^2=(x+b)^2+(y-a)^2 := by
  rw [thin_coil_center_projection_factor] at h
  have hz : (x*a+y*b)*(y*a-x*b)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · left
    nlinarith only [h₁]
  · right
    nlinarith only [h₂]

/-- All three nonanchor reference vertices are strictly
inside a thin quadratic annulus. -/
theorem thin_coil_reference_band (d : ℝ)
    (hd : 0 < d) (hu : d ≤ 1/16) :
    (1 < 1+4*d+5*d^2 ∧ 1+4*d+5*d^2 < 1+16*d) ∧
    (1 < 1+2*d+5*d^2 ∧ 1+2*d+5*d^2 < 1+16*d) ∧
    (1 < 1+6*d+10*d^2 ∧ 1+6*d+10*d^2 < 1+16*d) := by
  have hq : d^2 ≤ d/16 := by
    have h := mul_le_mul_of_nonneg_right hu (le_of_lt hd)
    nlinarith only [h]
  have hn : 0 ≤ d^2 := sq_nonneg d
  exact ⟨⟨by linarith only [hd,hn],by linarith only [hd,hq]⟩,
    ⟨by linarith only [hd,hn],by linarith only [hd,hq]⟩,
    ⟨by linarith only [hd,hn],by linarith only [hd,hq]⟩⟩

/-- The imaginary part of Q*S*conj(O) at the thin-band
reference square is nonzero, so its argument avoids pi Z. -/
theorem thin_coil_reference_angular_defect (d : ℝ) (hd : 0 < d) :
    (1+3*d+4*d^2)*(-d)+(-d-3*d^2)*(-1-3*d)
      = 3*d^2+5*d^3 ∧
    0 < 3*d^2+5*d^3 := by
  constructor
  · ring
  · positivity

/-- The inner connector lattice equation places the anchor
strictly between the two actual track endpoints. -/
theorem thin_coil_connector_interior (X tau B m mesh : ℝ)
    (ht : 0 < tau) (hmesh : mesh=Real.pi*tau)
    (hlo : -Real.pi < m*Real.pi-B)
    (hhi : m*Real.pi-B < 0)
    (h : X^2=1+tau*(m*Real.pi-B)) :
    1-mesh < X^2 ∧ X^2 < 1 := by
  have hl := mul_lt_mul_of_pos_left hlo ht
  have hh := mul_lt_mul_of_pos_left hhi ht
  constructor <;> nlinarith only [hl,hh,hmesh,h]

end SquarePeg
