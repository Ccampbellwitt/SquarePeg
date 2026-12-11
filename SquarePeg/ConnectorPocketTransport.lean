import SquarePeg.TwoEndedStrand
import SquarePeg.DirectCompletionDegree

namespace SquarePeg

/-! Coordinate certificates for two genuine corridor strands.
The topological degree, Jordan pockets, and global extraction remain paper-level. -/

theorem corridorTransport_square (x y u v : ℝ) :
    ((u-x)^2+(v-y)^2 = (y-v)^2+(u-x)^2) ∧
    ((u-x)*(y-v)+(v-y)*(u-x)=0) := by
  constructor <;> ring

/-- The fourth-corner transport error is exact, not asymptotic. -/
theorem corridorTransport_affine_error (a b y z eb ec : ℝ) :
    (a+eb+y-z)-((b+ec+y-z)-(b-a))=eb-ec ∧
    (y+(b-a)+ec-eb)-((z+(b-a)+ec-eb)+(b+ec+y-z)-b) = -ec := by
  constructor <;> ring

theorem corridorTransport_error_bound (eb ec e : ℝ)
    (hb : |eb| ≤ e) (hc : |ec| ≤ e) :
    (eb-ec)^2+ec^2 ≤ 5*e^2 := by
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  have h₁ : 0 ≤ (2*e-(eb-ec))*(2*e+(eb-ec)) :=
    mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ (e-ec)*(e+ec) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem corridorTransport_height_inverse (b h y z eb ec U V : ℝ)
    (hU : U=b+ec+y-z) (hV : V=z+h+ec-eb) :
    z-(V-h)=eb-ec ∧ y-(U-b+V-h)=eb-2*ec := by
  constructor <;> linarith

theorem corridorTransport_padding (eb ec e : ℝ)
    (hb : |eb| ≤ e) (hc : |ec| ≤ e) :
    |eb-ec| ≤ 2*e ∧ |eb-2*ec| ≤ 3*e := by
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [hb'.1,hb'.2,hc'.1,hc'.2]

theorem corridorTransport_side (h eb ec e y z : ℝ)
    (hb : |eb| ≤ e) (hc : |ec| ≤ e) (hh : 2*e < h) :
    0 < h-2*e ∧ (h-2*e)^2 ≤ (h+ec-eb)^2+(z-y)^2 := by
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have hp : 0 < h-2*e := by linarith
  have h₁ : h-2*e ≤ h+ec-eb := by linarith [hb'.2,hc'.1]
  have hm : 0 ≤ (h+ec-eb-(h-2*e))*(h+ec-eb+(h-2*e)) :=
    mul_nonneg (by linarith) (by linarith)
  exact ⟨hp, by nlinarith [sq_nonneg (z-y)]⟩

theorem corridorTransport_linear_degree_matrix :
    (1:ℝ)*1-(-1)*0=1 := by norm_num

theorem connectorContinuation_anchor_bounds (u v e : ℝ)
    (hu : u ≤ (21/100)*u+(11/10)*e)
    (hv : v ≤ (11/10)*u+e) :
    u ≤ (110/79)*e ∧ v ≤ (200/79)*e := by
  constructor <;> linarith

theorem connectorContinuation_padding (u v e m : ℝ)
    (he : 0 ≤ e) (hm : 3*e < m)
    (hu : u ≤ (110/79)*e) (hv : v ≤ (200/79)*e) :
    u < m ∧ v < m := by constructor <;> linarith

/-- A distant genuine witness prevents collapse at its contact. -/
theorem connectorWitness_noncollapse (x y d : ℝ)
    (hd : 0 < d) (h : d^2 ≤ (x-y)^2+(x+y)^2) :
    d^2/2 ≤ x^2+y^2 ∧ 0 < x^2+y^2 := by
  have hh : 0 < d^2 := by positivity
  constructor <;> nlinarith

end SquarePeg
