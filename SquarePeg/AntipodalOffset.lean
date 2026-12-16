import SquarePeg.OffsetRay
import Mathlib.Tactic.LinearCombination

/-!
# The fixed-carrier inference fails on a two-harmonic curve

Even the entire perpendicular relation on an exact exchange
carrier can have strictly positive midpoint separation. This
is a test of the carrier argument alone. It does not assert
square exclusion on the rest of the curve.
-/

noncomputable section
namespace SquarePeg.Exchange
open Set

def twoMode (ε : ℂ) (z : Circle) : ℂ := z + ε * (z:ℂ)^2

theorem twoMode_cont (ε : ℂ) : Continuous (twoMode ε) := by
  unfold twoMode
  fun_prop

theorem twoMode_inj {ε : ℂ} (small : 2 * ‖ε‖ < 1) : Function.Injective (twoMode ε) := by
  intro z w h
  have fac : ((z:ℂ) - w) * (1 + ε * (z + (w:ℂ))) = 0 := by
    rw [show ((z:ℂ) - w) * (1 + ε * (z + (w:ℂ))) = twoMode ε z - twoMode ε w
      by unfold twoMode; ring,h,sub_self]
  rcases mul_eq_zero.mp fac with e|e
  · exact Circle.ext (sub_eq_zero.mp e)
  · have b := norm_add_le (z:ℂ) (w:ℂ)
    rw [Circle.norm_coe,Circle.norm_coe] at b
    have eq : ε * (z + (w:ℂ)) = -1 := by linear_combination e
    have en := congrArg norm eq
    rw [norm_mul,norm_neg,norm_one] at en
    nlinarith [norm_nonneg ε]

private theorem middle_end {p : Band} (hp : height p = 0) :
    (endpoint (flip p) : ℂ) = -(endpoint p : ℂ) := by
  have e : (flip p).1 = p.1 := by
    apply Subtype.ext
    rw [show (flip p).1 = unitInterval.symm p.1 from rfl,unitInterval.coe_symm_eq]
    unfold height at hp
    linarith
  unfold endpoint
  rw [e,Circle.coe_mul,Circle.coe_mul]
  exact neg_mul (p.2 : ℂ) _

theorem middle_formulas (ε : ℂ) {p : Band} (hp : height p = 0) :
    vector (twoMode ε) p = 2 * (endpoint p : ℂ) ∧
    twiceMid (twoMode ε) p = 2 * ε * (endpoint p : ℂ)^2 := by
  unfold vector twiceMid twoMode
  rw [middle_end hp]
  constructor <;> ring

/-- Every quarter-turn contact on this carrier has normalized
offset of modulus exactly twice the perturbation size. -/
theorem antipodal_offset {ε : ℂ} (nz : ε ≠ 0) (small : 2 * ‖ε‖ < 1) :
    Continuous (twoMode ε) ∧ Function.Injective (twoMode ε) ∧
    ∃ K, Carrier K ∧ (∀ p ∈ K, chordLength (twoMode ε) p = 2) ∧
      (∃ S, Perpendicular (twoMode ε) K S) ∧
      ∀ p ∈ K, ∀ q ∈ K, vector (twoMode ε) q = Complex.I * vector (twoMode ε) p →
        ‖offset (twoMode ε) (p,q)‖ = 2 * ‖ε‖ ∧
        twiceMid (twoMode ε) p ≠ twiceMid (twoMode ε) q := by
  obtain ⟨K,hK,zero⟩ := zero_carrier continuous_height height_flip
    (c := -1) (by norm_num) (fun z => by simp [height])
  have level (p) (hp : p ∈ K) : chordLength (twoMode ε) p = 2 := by
    rw [← vector_norm,(middle_formulas ε (zero p hp)).1,norm_mul,Circle.norm_coe]
    norm_num
  refine ⟨twoMode_cont _,twoMode_inj small,K,hK,level,
    perpendicular_on (twoMode_cont _) hK (by norm_num : (0:ℝ) < 2) level,?_⟩
  intro p hp q hq per
  have a := middle_formulas ε (zero p hp)
  have b := middle_formulas ε (zero q hq)
  rw [a.1,b.1,mul_left_comm] at per
  have qr := mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) per
  have off : ‖offset (twoMode ε) (p,q)‖ = 2 * ‖ε‖ := by
    have num : twiceMid (twoMode ε) q - twiceMid (twoMode ε) p =
        -4 * ε * (endpoint p : ℂ)^2 := by
      rw [a.2,b.2,qr,mul_pow,Complex.I_sq]
      ring
    change ‖(twiceMid (twoMode ε) q - twiceMid (twoMode ε) p) / vector (twoMode ε) p‖ = _
    rw [num,norm_div,vector_norm,level p hp,norm_mul,norm_mul,norm_pow,Circle.norm_coe]
    norm_num
    ring
  refine ⟨off,fun eq => ?_⟩
  simp [offset,eq] at off
  exact nz off

end SquarePeg.Exchange
