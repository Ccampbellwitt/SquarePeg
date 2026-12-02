import SquarePeg.ConformalEnergyLocalization
import SquarePeg.EnvelopeCrosscuts

namespace SquarePeg

/-! Finite inequalities for the spectral concentration and four-point
Dirichlet-energy route. Analytic and Floer inputs remain hypotheses. -/

/-- Finite weighted Cauchy-Schwarz, used for truncated dyadic energies. -/
theorem spectral_weighted_cs {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) :
    (∑ i ∈ s, a i*b i)^2 ≤
      (∑ i ∈ s, (a i)^2)*(∑ i ∈ s, (b i)^2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq s a b

/-- A retained gap and two small errors require a nonzero energy product. -/
theorem spectral_retained_gap (eps C u v E J : ℝ)
    (he : 0 < eps) (hC : 0 < C) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hsmall : C*(u+v) ≤ eps/2)
    (hgap : eps ≤ C*(u+v+Real.sqrt (E*J))) :
    eps^2/4 ≤ C^2*(E*J) := by
  have hs : 0 ≤ Real.sqrt (E*J) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (E*J))^2=E*J :=
    Real.sq_sqrt (mul_nonneg hE hJ)
  have h : eps/2 ≤ C*Real.sqrt (E*J) := by linarith only [hsmall,hgap]
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ C*Real.sqrt (E*J)+eps/2 by positivity)
  calc
    eps^2/4 ≤ (C*Real.sqrt (E*J))^2 := by nlinarith only [hp]
    _ = C^2*(E*J) := by rw [mul_pow,hsq]

/-- If all four marginals give small mass to the bad set, they
cannot cover an entire probability ensemble. -/
theorem spectral_four_marginal_budget (p q r s b : ℝ)
    (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b) (hs : s ≤ b)
    (hcover : 1 ≤ p+q+r+s) : 1 ≤ 4*b := by linarith

/-- A finite separated family with equal lower energy cost. -/
theorem spectral_packing_budget {ι : Type*} (s : Finset ι)
    (e : ι → ℝ) (cost total : ℝ)
    (hcost : ∀ i ∈ s, cost ≤ e i)
    (htotal : (∑ i ∈ s, e i) ≤ total) :
    (s.card : ℝ)*cost ≤ total :=
  crosscut_length_budget s e cost total hcost htotal

/-- At the midpoint angle, subadditivity gives the lower action gap
from zero, but not an upper gap from total area. -/
theorem spectral_half_area_lower (A ell : ℝ)
    (h : A ≤ ell+ell) : A/2 ≤ ell := by linarith

/-- Equal real capped actions with different integer corrections
force a large local action. -/
theorem spectral_capping_switch (A S T : ℝ) (j k : ℤ)
    (hA : 0 < A) (hjk : j ≠ k)
    (h : S+(j:ℝ)*A=T+(k:ℝ)*A) :
    A/2 ≤ max |S| |T| := by
  have hr : (1:ℝ) ≤ |(k:ℝ)-(j:ℝ)| := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hi : j+1 ≤ k := by omega
      have hc : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hi
      exact le_trans (by linarith only [hc]) (le_abs_self _)
    · have hi : k+1 ≤ j := by omega
      have hc : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hi
      exact le_trans (by linarith only [hc]) (neg_le_abs _)
  have hdiff : S-T=((k:ℝ)-(j:ℝ))*A := by linarith only [h]
  have hab : |S-T|=|(k:ℝ)-(j:ℝ)| * A := by
    rw [hdiff,abs_mul,abs_of_pos hA]
  have hlow := mul_le_mul_of_nonneg_right hr hA.le
  have hup : |S-T| ≤ |S|+|T| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le S 0 T
  linarith only [hab,hlow,hup,le_max_left |S| |T|,le_max_right |S| |T|]

/-- The midpoint equation cancels the linear part of a translated
squared distance (one coordinate of a linear functional). -/
theorem spectral_midpoint_linear_cancel (x₁ x₂ x₃ x₄ p : ℝ)
    (h : x₁+x₂=x₃+x₄) :
    p*x₁+p*x₂-p*x₃-p*x₄=0 := by
  calc
    _ = p*(x₁+x₂-(x₃+x₄)) := by ring
    _ = 0 := by rw [h,sub_self,mul_zero]

/-- Four evaluations of a cumulative positive measure in an interval
of mass M have alternating sum of magnitude at most 2M. -/
theorem spectral_positive_arc_budget (a b c d lo M : ℝ)
    (ha : lo ≤ a ∧ a ≤ lo+M) (hb : lo ≤ b ∧ b ≤ lo+M)
    (hc : lo ≤ c ∧ c ≤ lo+M) (hd : lo ≤ d ∧ d ≤ lo+M) :
    |a+b-c-d| ≤ 2*M := by
  exact abs_le.mpr ⟨by linarith [ha.1,hb.1,hc.2,hd.2],
    by linarith [ha.2,hb.2,hc.1,hd.1]⟩

/-- A pairwise sum-of-square-roots estimate implies the energy
bound twice the sum of the two pair energies. -/
theorem spectral_pair_energy_upper (K a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : K ≤ (Real.sqrt a+Real.sqrt b)^2) :
    K ≤ 2*(a+b) := by
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  nlinarith only [h,ha',hb',sq_nonneg (Real.sqrt a-Real.sqrt b)]

/-- The row/column bottleneck criterion on a 2-by-2 edge matrix.
Each vertex has an incident edge of weight at most B. -/
theorem spectral_matching_bottleneck (a b c d B : ℝ)
    (h₁ : min a b ≤ B) (h₂ : min c d ≤ B)
    (h₃ : min a c ≤ B) (h₄ : min b d ≤ B) :
    (a ≤ B ∧ d ≤ B) ∨ (b ≤ B ∧ c ≤ B) := by
  by_cases ha : a ≤ B
  · by_cases hd : d ≤ B
    · exact Or.inl ⟨ha,hd⟩
    · right
      constructor
      · by_contra! h
        have hh : B < min b d := lt_min h (lt_of_not_ge hd)
        linarith
      · by_contra! h
        have hh : B < min c d := lt_min h (lt_of_not_ge hd)
        linarith
  · right
    constructor
    · by_contra! h
      have hh : B < min a b := lt_min (lt_of_not_ge ha) h
      linarith
    · by_contra! h
      have hh : B < min a c := lt_min (lt_of_not_ge ha) h
      linarith

/-- A matching using only edges below B has sum at most 2B. -/
theorem spectral_matching_upper (a b c d B : ℝ)
    (h₁ : min a b ≤ B) (h₂ : min c d ≤ B)
    (h₃ : min a c ≤ B) (h₄ : min b d ≤ B) :
    min (a+d) (b+c) ≤ 2*B := by
  rcases spectral_matching_bottleneck a b c d B h₁ h₂ h₃ h₄ with h | h
  · exact le_trans (min_le_left _ _) (by linarith [h.1,h.2])
  · exact le_trans (min_le_right _ _) (by linarith [h.1,h.2])

/-- Positive Ptolemy products give a lower bound for their ratio. -/
theorem spectral_ptolemy_ratio (X Y Z : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (h : Z ≤ X+Y) :
    min X Y / 2 ≤ X*Y/Z := by
  apply (le_div_iff₀ hZ).2
  rcases le_total X Y with hxy | hyx
  · rw [min_eq_left hxy]
    have hh : Z ≤ 2*Y := by linarith
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ X/2 by positivity)
    nlinarith only [hm]
  · rw [min_eq_right hyx]
    have hh : Z ≤ 2*X := by linarith
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ Y/2 by positivity)
    nlinarith only [hm]

/-- The action gap plus the four-point upper bound forces isolation. -/
theorem spectral_isolated_corner_budget (eps T K B : ℝ)
    (hT : 0 < T) (hgap : eps^2 ≤ T*K) (hK : K ≤ 4*B) :
    eps^2/(4*T) ≤ B := by
  apply (div_le_iff₀ (show 0 < 4*T by positivity)).2
  have h := mul_le_mul_of_nonneg_left hK hT.le
  nlinarith only [hgap,h]

/-- Inverting the pairwise logarithmic kernel gives the exponential
separation inequality. -/
theorem spectral_exp_isolation (x k : ℝ)
    (hx : 0 ≤ x) (h : k ≤ Real.log (1+x^2)) :
    Real.exp k-1 ≤ x^2 := by
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity : 0 < 1+x^2)] at h'
  linarith

/-- A total variation bound for action transport in a collar. -/
theorem spectral_transport_escape (eps D V E : ℝ)
    (hD : 0 < D) (hE : 2*E ≤ eps/2)
    (h : eps ≤ D^2*V+2*E) :
    eps/(2*D^2) ≤ V := by
  apply (div_le_iff₀ (show 0 < 2*D^2 by positivity)).2
  nlinarith only [hE,h]

end SquarePeg
