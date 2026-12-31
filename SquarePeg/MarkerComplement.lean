import SquarePeg.ObserverMarker
import SquarePeg.ReturnSides

/-! A marked side-pair match needs complementary fractions, not merely
a common observer. This is algebraic and does not assert that the
required match occurs on the original continua. -/

namespace SquarePeg.MarkerComplement

theorem offset_contact {u v a b : ℂ} {l m : ℝ} (total : l + m = 1)
    (h₁ : v-u = (1-(l:ℂ)*(1+Complex.I))*a)
    (h₂ : v-u = (1-(m:ℂ)*(1-Complex.I))*b) :
    b = -Complex.I*a := by
  have totalC : (l:ℂ)+(m:ℂ)=1 := by exact_mod_cast total
  have me : (m:ℂ)=1-(l:ℂ) := by linear_combination totalC
  have den : 1-(m:ℂ)*(1-Complex.I)=Complex.I*(1-(l:ℂ)*(1+Complex.I)) := by
    rw [me]
    linear_combination (l:ℂ)*Complex.I_sq
  have nz : 1-(l:ℂ)*(1+Complex.I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [Complex.mul_re, Complex.mul_im] at hre him
    linarith
  have eq : (1-(l:ℂ)*(1+Complex.I))*a =
      (1-(l:ℂ)*(1+Complex.I))*(Complex.I*b) := by
    rw [← h₁,h₂,den]
    ring
  have prod : (1-(l:ℂ)*(1+Complex.I))*(a-Complex.I*b)=0 := by
    linear_combination eq
  have ab : a=Complex.I*b := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nz)
  rw [ab]
  linear_combination b*Complex.I_sq

theorem complementary_square {Γ : Set ℂ} {u v a b : ℂ} {l m : ℝ}
    (ne : u ≠ v) (hu : u ∈ Γ) (ha : u+a ∈ Γ)
    (hc : u+(1-Complex.I)*a ∈ Γ) (hb : u+b ∈ Γ)
    (total : l+m=1)
    (h₁ : v-u=(1-(l:ℂ)*(1+Complex.I))*a)
    (h₂ : v-u=(1-(m:ℂ)*(1-Complex.I))*b) :
    ∃ p w : ℂ, w ≠ 0 ∧ p ∈ Γ ∧ p+w ∈ Γ ∧
      p+w+Complex.I*w ∈ Γ ∧ p+Complex.I*w ∈ Γ := by
  have ab := offset_contact total h₁ h₂
  have na : a ≠ 0 := by
    intro e
    rw [e,mul_zero] at h₁
    exact ne (sub_eq_zero.mp h₁).symm
  refine ⟨u,-Complex.I*a,mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) na,
    hu,?_,?_,?_⟩
  · rw [← ab]
    exact hb
  · have e : u+(-Complex.I*a)+Complex.I*(-Complex.I*a)=u+(1-Complex.I)*a := by
      linear_combination (-a)*Complex.I_sq
    rw [e]
    exact hc
  · have e : u+Complex.I*(-Complex.I*a)=u+a := by
      linear_combination (-a)*Complex.I_sq
    rw [e]
    exact ha

end SquarePeg.MarkerComplement
