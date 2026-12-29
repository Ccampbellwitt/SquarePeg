import SquarePeg.MovingProbes
import SquarePeg.ContactTurn

/-! # Perpendicular diagonals and a signed midpoint coordinate

The frame has X = 0, W = 1. The geometric argument supplying the
initial degree is in docs/normal-sweep.md. The connected selection
below takes nonliftability as a hypothesis.
-/
noncomputable section
namespace SquarePeg.NormalSweep
open Set RelativePhase AlignedIncidence
open scoped unitInterval

def hub (t s d : ℝ) : ℂ := (1+Complex.I*↑t)*(↑s-Complex.I*↑d)
def left (t s d : ℝ) : ℂ := hub t s d - Complex.I*↑t
def right (t s d : ℝ) : ℂ := 1+hub t s d + Complex.I*↑t

theorem midpoint (t s d : ℝ) :
    right t s d-left t s d-1=2*Complex.I*↑t := by
  unfold right left
  ring

theorem opposite_side (t s d : ℝ) :
    right t s d-left t s d=1+2*Complex.I*↑t := by
  unfold right left
  ring

theorem diagonal_factor (t s d : ℝ) :
    1-left t s d = (1+Complex.I*↑t)*(1-↑s+Complex.I*↑d) ∧
    -right t s d = (1+Complex.I*↑t)*(-1-↑s+Complex.I*↑d) := by
  unfold right left hub
  constructor <;> ring

theorem orthogonal {t s d : ℝ} (hu : s^2+d^2=1) :
    (1-left t s d).re * (-right t s d).re +
      (1-left t s d).im * (-right t s d).im = 0 := by
  simp [left,right,hub]
  linear_combination (1+t^2)*hu

theorem lengths {t s d : ℝ} (hu : s^2+d^2=1) :
    ‖1-left t s d‖^2=2*(1+t^2)*(1-s) ∧
    ‖right t s d‖^2=2*(1+t^2)*(1+s) := by
  simp [left,right,hub,Complex.sq_norm,Complex.normSq_apply]
  constructor <;> linear_combination (1+t^2)*hu

theorem equal_iff {t s d : ℝ} (hu : s^2+d^2=1) :
    ‖1-left t s d‖^2=‖right t s d‖^2 ↔ s=0 := by
  obtain ⟨a,b⟩ := lengths (t:=t) hu
  rw [a,b,mul_right_inj' (by positivity : 2*(1+t^2) ≠ 0)]
  constructor <;> intro e <;> linarith

theorem midpoint_iff (t s d : ℝ) :
    right t s d-left t s d-1=0 ↔ t=0 := by
  rw [midpoint]
  simp

theorem joint_iff {t s d : ℝ} (hu : s^2+d^2=1) :
    (right t s d-left t s d-1=0 ∧ ‖1-left t s d‖^2=‖right t s d‖^2) ↔
      t=0 ∧ s=0 := by rw [midpoint_iff,equal_iff hu]

theorem square_frame {d : ℝ} (hu : (0:ℝ)^2+d^2=1) (hd : 0≤d) :
    left 0 0 d = -Complex.I ∧ right 0 0 d = 1-Complex.I := by
  have e : d=1 := by nlinarith
  simp [e,left,right,hub,sub_eq_add_neg]

theorem axis_frame (t : ℝ) :
    left t 0 1=↑t-Complex.I*(1+↑t) ∧
    right t 0 1=1+↑t-Complex.I*(1-↑t) := by
  unfold left right hub
  simp only [Complex.ofReal_zero,Complex.ofReal_one]
  constructor <;> linear_combination -↑t*Complex.I_sq

theorem short_base (t s d : ℝ) :
    ‖right t s d-left t s d‖^2=1+4*t^2 := by
  rw [opposite_side]
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem radius {t s d : ℝ} (hu : s^2+d^2=1) :
    ‖hub t s d‖^2=1+t^2 := by
  rw [Complex.sq_norm]
  simp [hub,Complex.normSq_apply]
  linear_combination (1+t^2)*hu

theorem left_end (t : ℝ) : left t 1 0=1 := by
  simp [left,hub]

theorem right_end (t : ℝ) : right t (-1) 0=0 := by
  simp [right,hub]

theorem leg_clearance {m r : ℝ} (hm : 0≤m) (hr : 0≤r) (he : m^2=1+r^2) :
    0<m-r ∧ (m-r)*(m+r)=1 := by
  constructor <;> nlinarith

theorem legs {t s d : ℝ} (hu : s^2+d^2=1) :
    0 < ‖hub t s d‖-|t| ∧ ‖hub t s d‖-|t| ≤ ‖left t s d‖ ∧
    ‖hub t s d‖-|t| ≤ ‖right t s d-1‖ := by
  have hc := leg_clearance (norm_nonneg (hub t s d)) (abs_nonneg t)
    (by rw [sq_abs,radius hu])
  refine ⟨hc.1,?_,?_⟩
  · simpa [left,norm_mul] using norm_sub_norm_le (hub t s d) (Complex.I*↑t)
  · rw [show right t s d-1=hub t s d-(-(Complex.I*↑t)) by unfold right; ring]
    simpa [norm_mul] using norm_sub_norm_le (hub t s d) (-(Complex.I*↑t))

theorem axis_clearance (t : ℝ) :
    1/2 ≤ ‖left t 0 1‖^2 ∧ 1/2 ≤ ‖right t 0 1-1‖^2 := by
  rw [(axis_frame t).1,(axis_frame t).2]
  simp [Complex.sq_norm,Complex.normSq_apply]
  constructor <;> nlinarith [sq_nonneg (2*t+1),sq_nonneg (2*t-1)]

theorem hub_coordinates (t s d : ℝ) :
    (hub t s d).re=s+t*d ∧ (hub t s d).im= -(d-s*t) := by
  simp [hub]
  ring

theorem shear_identity {s d : ℝ} (t : ℝ) (hu : s^2+d^2=1) :
    (s+t*d)^2+(d-s*t)^2=1+t^2 := by
  linear_combination (1+t^2)*hu

theorem reciprocal {t s d : ℝ} (hu : s^2+d^2=1) (hd : 0<d) (hc : s+t*d=0) :
    0 < d-s*t+t ∧ 0 < d-s*t-t ∧ (d-s*t+t)*(d-s*t-t)=1 := by
  have eq := shear_identity t hu
  rw [hc] at eq
  have hb : 0 < d-s*t := by
    rw [show s = -t*d by linarith]
    nlinarith [mul_nonneg hd.le (sq_nonneg t)]
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem leg_product {t s d : ℝ} (hu : s^2+d^2=1) :
    ‖left t s d‖^2 * ‖right t s d-1‖^2 = 1+4*t^2*(s+t*d)^2 := by
  have e := shear_identity t hu
  simp [Complex.sq_norm,Complex.normSq_apply,left,right,(hub_coordinates t s d).1,
    (hub_coordinates t s d).2]
  linear_combination ((s+t*d)^2+(d-s*t)^2-t^2+1)*e

theorem passage {K : Type*} [MetricSpace K] [CompactSpace K]
    {F : K → Circle} (cf : Continuous F) (he : Essential ∅ F)
    {W : I → Circle} (cw : Continuous W) :
    ∃ T : Set K, IsCompact T ∧ IsConnected T ∧ F '' T = range W := by
  let R : K → I → I → Prop := fun x u _ => F x = W u
  let A := F ⁻¹' range W
  have ca : IsCompact A := ((isCompact_range cw).isClosed.preimage cf).isCompact
  have forced : ForceComponent.Forces A R := by
    intro f g hf _
    obtain ⟨x,e⟩ := ContactTurn.requested_phase he cf cw hf
    exact ⟨x,⟨f x,e.symm⟩,e⟩
  obtain ⟨T,sub,ct,kt,test⟩ := ForceComponent.component (R:=R) ca
    (fun f _ hf _ => ca.isClosed.inter (isClosed_eq cf (cw.comp hf))) forced
  refine ⟨T,ct,kt,Subset.antisymm (image_subset_iff.mpr sub) ?_⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,hx,e⟩ := test (fun _ => u) (fun _ => u) continuous_const continuous_const
  exact ⟨x,hx,e⟩

/-! Exact equal perpendicular diagonals. The complex ratio of the opposite
side to the base is a + i b. The signed tangential excess is a - 1. -/

def y (a b : ℝ) : ℂ := ⟨(1-a+b)/2,-(1+a+b)/2⟩
def z (a b : ℝ) : ℂ := ⟨(1+a+b)/2,(-1-a+b)/2⟩

theorem side_ratio (a b : ℝ) : z a b-y a b = ⟨a,b⟩ := by
  apply Complex.ext <;> simp [z,y] <;> ring

theorem diagonal_turn (a b : ℝ) : -z a b=Complex.I*(1-y a b) := by
  apply Complex.ext <;> simp [z,y] <;> ring

theorem common_midpoint (a b : ℝ) : z a b-y a b-1=0 ↔ a=1 ∧ b=0 := by
  rw [side_ratio,sub_eq_zero,Complex.ext_iff]
  rfl

theorem signed_slice (h : ℝ) :
    y (1+h) 0=⟨-h/2,-(1+h/2)⟩ ∧ z (1+h) 0=⟨1+h/2,-(1+h/2)⟩ := by
  constructor <;> apply Complex.ext <;> simp [y,z] <;> ring

theorem signed_square : y 1 0= -Complex.I ∧ z 1 0=1-Complex.I := by
  constructor <;> apply Complex.ext <;> norm_num [y,z]

theorem collision (a b : ℝ) : z a b=y a b ↔ a=0 ∧ b=0 := by
  rw [← sub_eq_zero,side_ratio,Complex.ext_iff]
  rfl

theorem end_swap : y (-1) 0 = 1 ∧ z (-1) 0 = 0 := by
  constructor <;> apply Complex.ext <;> norm_num [y,z]

theorem side_squares (a b : ℝ) :
    ‖y a b‖^2=(a^2+(b+1)^2)/2 ∧ ‖1-z a b‖^2=(a^2+(b-1)^2)/2 ∧
    ‖z a b-y a b‖^2=a^2+b^2 ∧ ‖z a b‖^2=((a+1)^2+b^2)/2 ∧
    ‖1-y a b‖^2=((a+1)^2+b^2)/2 := by
  simp [side_ratio,y,z,Complex.sq_norm,Complex.normSq_apply]
  all_goals try ring_nf
  all_goals simp

theorem band_clearance {a b r : ℝ} (hr : 0≤r) (hr1 : r≤1) (h : a^2+b^2≤r^2) :
    (1-r)^2/2 ≤ ‖y a b‖^2 ∧ (1-r)^2/2 ≤ ‖1-z a b‖^2 ∧
    (1-r)^2/2 ≤ ‖z a b‖^2 ∧ (1-r)^2/2 ≤ ‖1-y a b‖^2 := by
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := side_squares a b
  rw [h₁,h₂,h₃,h₄]
  have h₅ : -r≤a := by nlinarith [sq_nonneg b]
  have h₆ : -r≤b := by nlinarith [sq_nonneg a]
  have h₇ : b≤r := by nlinarith [sq_nonneg a]
  have v : (1-r)^2 ≤ (b+1)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have w : (1-r)^2 ≤ (1-b)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have u : (1-r)^2 ≤ (a+1)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [u,v,w,sq_nonneg a,sq_nonneg b]

theorem signed_gap {a b r : ℝ} (hr : 0≤r) (lt : r<1) (h : a^2+b^2=r^2) :
    a-1<0 ∧ 1-r≤1-a ∧ 1-a≤1+r ∧ -r≤b ∧ b≤r := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg a,sq_nonneg b]

theorem kite (r : ℝ) :
    1+((r-1):ℝ)^2*2+2*(r-1) = r^2+(1-r)^2 ∧
    1/2 ≤ r^2+(1-r)^2 ∧ (2*r^2=2 ↔ r=1 ∨ r= -1) := by
  refine ⟨by ring,by nlinarith [sq_nonneg (2*r-1)],?_⟩
  constructor
  · intro e
    exact mul_eq_zero.mp (show (r-1)*(r- -1)=0 by nlinarith) |>.imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl|rfl) <;> norm_num

theorem fixed_excess_zero {K : Type*} [TopologicalSpace K] {S : Set K}
    (conn : IsPreconnected S) {a b : K → ℝ} (ca : ContinuousOn a S)
    (nb : ∀ x ∈ S, b x = 0) {p q : K} (hp : p ∈ S) (hq : q ∈ S)
    (lo : a p ≤ 1) (hi : 1 ≤ a q) :
    ∃ x ∈ S, y (a x) (b x) = -Complex.I ∧ z (a x) (b x) = 1-Complex.I := by
  obtain ⟨x,hx,he⟩ := conn.intermediate_value hp hq ca (show (1:ℝ) ∈ Icc (a p) (a q) from ⟨lo,hi⟩)
  exact ⟨x,hx,by rw [he,nb x hx]; exact signed_square⟩

/-! A sector avoiding all three adjacent collisions. -/

theorem sector_bound {a b : ℝ} (h : 2 ≤ 2*a+|b|) :
    1/10 ≤ ‖y a b‖^2 ∧ 1/10 ≤ ‖1-z a b‖^2 ∧
    4/5 ≤ ‖z a b-y a b‖^2 ∧ 8/5 ≤ ‖z a b‖^2 ∧ 8/5 ≤ ‖1-y a b‖^2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := side_squares a b
  rw [h₁,h₂,h₃,h₄,h₅]
  have basic (x y c : ℝ) (hc : 0≤c) (hxy : c≤2*x+|y|) :
      c^2 ≤ 5*(x^2+y^2) := by
    have hh := (sq_le_sq₀ hc (hc.trans hxy)).mpr hxy
    have he : (2*x+|y|)^2+(x-2*|y|)^2=5*(x^2+y^2) := by
      linear_combination 5*sq_abs y
    linarith only [hh,he,sq_nonneg (x-2*|y|)]
  have u : |b| ≤ |b+1|+1 := by
    simpa using abs_sub (b+1) 1
  have v : |b| ≤ |b-1|+1 := by
    simpa using abs_add_le (b-1) 1
  have p := basic a (b+1) 1 (by norm_num) (by linarith)
  have q := basic a (b-1) 1 (by norm_num) (by linarith)
  have r := basic a b 2 (by norm_num) h
  have s := basic (a+1) b 4 (by norm_num) (by linarith)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [p,q,r,s]

theorem ray_sector {p r : ℝ} (hp : |p| ≤ 1) (hr : 0≤r) :
    2 ≤ 2*(1+r*(1-3*|p|/2))+|r*p| := by
  rw [abs_mul,abs_of_nonneg hr]
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hp)]

theorem ray_errors {p r : ℝ} (hr : 0<r) :
    (1+r*(1-3*|p|/2)=1 ↔ |p|=2/3) ∧ (r*p=0 ↔ p=0) ∧
    ¬(1+r*(1-3*|p|/2)=1 ∧ r*p=0) := by
  have h : r*p=0 ↔ p=0 := by simp [hr.ne']
  refine ⟨?_,h,?_⟩
  · rw [show 1+r*(1-3*|p|/2)=1 ↔ r*(1-3*|p|/2)=0 by constructor <;> intro k <;> linarith,
        mul_eq_zero, or_iff_right hr.ne']
    constructor <;> intro k <;> linarith
  · rintro ⟨e,g⟩
    rw [h.mp g,abs_zero] at e
    linarith

end SquarePeg.NormalSweep
end
