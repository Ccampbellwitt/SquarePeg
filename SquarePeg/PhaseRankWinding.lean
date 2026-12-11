import SquarePeg.WindingTurnaroundAudit

namespace SquarePeg

/-! Scalar certificates only. Phase matching, topology, continuous rigidity
and multiscale extraction are paper-level in the accompanying note. -/

theorem phase_rank_determinant (A B C D : ℝ) :
    (A-D)*((B+D)*C) -
    A*((B-D)*D-(B+D)*(C-D)) -
    D*((B-D)*C) =
    2*(A*B*C-A*B*D+A*C*D-B*C*D) := by ring

theorem phase_rank_reciprocal (A B C D a b c d : ℝ)
    (ha : A*a=1) (hb : B*b=1) (hc : C*c=1) (hd : D*d=1) :
    A*B*C-A*B*D+A*C*D-B*C*D = A*B*C*D*(b+d-a-c) := by
  calc
    _ = A*B*C*(D*d)-A*B*D*(C*c)+A*C*D*(B*b)-B*C*D*(A*a) := by
      rw [ha,hb,hc,hd]
      ring
    _ = _ := by ring

theorem phase_rank_inverse_power_gap (m x y : ℝ) :
    (m+y)^2+(m-y)^2-((m+x)^2+(m-x)^2) = 2*(y^2-x^2) := by ring

theorem phase_rank_square_coordinates (x y u v : ℝ) :
    (x+u)^2+(y+v)^2+(x-u)^2+(y-v)^2 =
    (x-v)^2+(y+u)^2+(x+v)^2+(y-u)^2 := by ring

theorem phase_rank_error_faces (lo hi target E err : ℝ)
    (hl : lo+E < target) (hh : target < hi-E)
    (he : |err| ≤ E) :
    lo+err-target < 0 ∧ 0 < hi+err-target := by
  have h := abs_le.mp he
  constructor <;> linarith

theorem phase_rank_angle_error (a b e : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e) :
    |a-b| ≤ 2*e := by
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith

theorem phase_rank_near_band_width (e f g a T : ℝ)
    (ha : 0 ≤ a) (hT : 1 ≤ T) (hg : 0 ≤ g)
    (he : e ≤ a*g) (hf : f ≤ a*g) (hf0 : 0 ≤ f) :
    T*(e+2*f)-2*f ≤ 3*a*(T*g) := by
  have h₁ : e+2*f ≤ 3*a*g := by linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ T by linarith)
  nlinarith only [h₂,hf0]

theorem phase_rank_mass_budget (R k T M B p W : ℝ)
    (hW : W=k*R^4/4)
    (h : k*R^2 ≤ 2100*T*(4*p*M+B)) :
    W ≤ 525*T*(4*p*M+B)*R^2 := by
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg R)
  nlinarith only [hh,hW]

theorem phase_rank_local_length (R c L p : ℝ)
    (hR : 0 < R) (h : c-2*p*R^2 ≤ R/2*L+R^2) :
    2*c/R-(4*p+2)*R ≤ L := by
  have hh : 2*c ≤ (L+(4*p+2)*R)*R := by nlinarith only [h]
  have hq := (div_le_iff₀ hR).2 hh
  linarith

theorem phase_rank_affine_midpoint (a b x y : ℝ) :
    a*((x+y)/2)+b=((a*x+b)+(a*y+b))/2 := by ring

theorem phase_rank_affine_composition (a b c d x : ℝ) :
    a*(c*x+d)+b=(a*c)*x+(a*d+b) := by ring

theorem phase_rank_affine_commute (a b c d : ℝ)
    (h : a*d+b=c*b+d) :
    (a-1)*d=(c-1)*b := by linarith only [h]

theorem phase_rank_affine_fixed_point (a b q x : ℝ)
    (h : b=(1-a)*q) :
    a*x+b-q=a*(x-q) := by rw [h]; ring

theorem phase_rank_distributed_budget (H E K n : ℝ)
    (hK : 0 ≤ K) (h : H ≥ K-2*E) (hn : 0 < n) :
    (K-2*E)/n ≤ H/n := by
  exact div_le_div_of_nonneg_right h (le_of_lt hn)

theorem phase_rank_partition_step (a b c : ℝ) :
    (b-a)+(c-b)=c-a := by ring

end SquarePeg
