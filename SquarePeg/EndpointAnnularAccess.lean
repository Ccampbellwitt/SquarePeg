import SquarePeg.TwoCenterContactWall

namespace SquarePeg

/-! Scalar certificates for endpoint-charge extraction and annular access.
The Jordan-domain, lifted-strip crossing and winding arguments are paper-level. -/

theorem endpointAccess_scale_selection (c D s M : ℝ)
    (hc : 0 < c) (hD : 0 < D) (hs : 0 < s)
    (h : c ≤ 32 * Real.pi * D * s * M) :
    0 < M := by
  by_contra hn
  have hm : M ≤ 0 := le_of_not_gt hn
  have hp : 0 ≤ 32 * Real.pi * D * s := by
    positivity
  have hz := mul_nonpos_of_nonneg_of_nonpos hp hm
  linarith

theorem endpointAccess_scale_growth (D s M k : ℝ)
    (hD : 0 < D) (hs : s ≤ D) (hM : 0 ≤ M)
    (h : k ≤ D*s*M) :
    k ≤ D^2*M := by
  have h1 := mul_le_mul_of_nonneg_left hs hD.le
  have h2 := mul_le_mul_of_nonneg_right h1 hM
  nlinarith only [h,h2]

theorem endpointAccess_charge_pair (a b : ℝ) :
    -(a+b)/2 = -a/2-b/2 := by ring

theorem endpointAccess_charge_join (a b c : ℝ) :
    -(a+b)/2-(b+c)/2 = -(a+b+c)+(a+c)/2 := by ring

theorem endpointAccess_split_charge (a b m : ℝ)
    (h : m ≤ |a-b|) :
    m/2 ≤ max |a| |b| := by
  have h1 : |a-b| ≤ |a|+|b| := abs_sub _ _
  have h2 : |a| ≤ max |a| |b| := le_max_left _ _
  have h3 : |b| ≤ max |a| |b| := le_max_right _ _
  linarith

theorem endpointAccess_wall_count (N K C1 C2 : ℝ)
    (h : N-K-2 ≤ C1+C2) :
    N ≤ K+2+C1+C2 := by linarith

theorem endpointAccess_linear_caps (N n1 n2 d t1 t2 : ℝ)
    (hd : 0 ≤ d) (hN : N-1 ≤ n1+n2)
    (h1 : (n1-1)*d ≤ t1) (h2 : (n2-1)*d ≤ t2) :
    (N-3)*d ≤ t1+t2 := by
  have hm := mul_le_mul_of_nonneg_right hN hd
  nlinarith only [hm,h1,h2]

theorem endpointAccess_wall_concentration (U L A B N K d : ℝ)
    (h : d*(N-K-4) ≤ (A-L)+(U-B)) :
    B-A ≤ U-L-d*N+d*(K+4) := by linarith

theorem endpointAccess_scale_local_cost (s D k A C : ℝ)
    (hs : 0 < s) (hD : 0 < D)
    (h : k ≤ D*s*(A+C)) :
    k/D ≤ s*(A+C) := by
  apply (div_le_iff₀ hD).2
  nlinarith only [h]

theorem endpointAccess_weighted_radial_threshold (R D N c : ℝ)
    (hR : 0 < R) (hD : 0 < D)
    (h : c ≤ D*R*N) :
    c/D ≤ R*N := by
  apply (div_le_iff₀ hD).2
  nlinarith only [h]

end SquarePeg
