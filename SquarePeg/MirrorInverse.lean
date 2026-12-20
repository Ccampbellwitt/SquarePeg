import SquarePeg.MirrorPair

/-!
# The second symmetry in the same chart

For a point Z use M(Z)/M(C). The fixed generalized circle is the
real axis in this coordinate. A reflected pair has conjugate values.
-/
noncomputable section
namespace SquarePeg.Mirror.Reading
open Set Real Encounter
open scoped ComplexConjugate unitInterval

variable (d : Reading)

def position (t : ℝ) := mob d.R (d.γ t) / mob d.R (d.γ d.c)

def Inverse (k : ℤ) (x y : ℝ) :=
  d.Opposite x y ∧ d.position y = conj (d.position x) ∧
    (d.φ y - d.φ d.c) + (d.φ x - d.φ d.c) = k

theorem spin_ratio (s : ℝ) : Spin (mob d.R (d.γ s)) (d.φ s) :=
  spin_mob (d.off s) (d.data.valid s).2.2

theorem position_injective {x y} (e : d.position x = d.position y) :
    d.γ x = d.γ y :=
  mob_inj d.ne (d.off x) (d.off y) ((div_left_inj' (d.off _).ne).mp e)

theorem recover_inverse {x y : ℝ} {k : ℤ} (o : d.Opposite x y)
    (h : d.L y = reflect k (d.L x)) : d.Inverse k x y := by
  have u := congrArg Complex.re h
  have v := congrArg Complex.im h
  simp [L,reflect] at u v
  have a := ((d.spin_ratio y).mul (d.spin_ratio d.c).star).shift k
  have b := (d.spin_ratio x).star.mul (d.spin_ratio d.c)
  rw [show d.φ y + -d.φ d.c - k = -d.φ x + d.φ d.c by linarith] at a
  have e : ‖mob d.R (d.γ y)‖ = ‖mob d.R (d.γ x)‖ :=
    Real.log_injOn_pos (norm_pos_iff.mpr (d.off y).ne) (norm_pos_iff.mpr (d.off x).ne) v
  refine ⟨o,?_,by linarith⟩
  rw [position,position,map_div₀]
  apply (div_eq_div_iff (d.off _).ne ((map_ne_zero _).mpr (d.off _).ne)).mpr
  exact determine a b (by simp [norm_mul,e])

theorem inverse {n : ℤ} (w : d.φ d.r - d.φ d.c = n) (k : ℤ)
    (m : 0 < k*(2*n-k)) : ∃ x y, d.Inverse k x y := by
  obtain ⟨x,y,o,e⟩ := d.actual ((d.sheets w).vertical k m)
  exact ⟨x,y,d.recover_inverse o e⟩

theorem different_tests {x y : ℝ} {j k : ℤ} (r : d.Reflected j x y) (a : d.Inverse k x y) :
    False := by
  have h : height d.R (d.γ y) = height d.R (d.γ x) := by
    unfold height
    congr 1
    have e := congrArg (fun z : ℂ => ‖z‖) a.2.1
    simp only [position,norm_div,RCLike.norm_conj] at e
    exact (div_left_inj' (norm_ne_zero_iff.mpr (d.off _).ne)).mp e
  have p := ((d.data.valid y).2.2).shift j
  rw [show d.φ y - j = d.φ x by linarith [r.2.2]] at p
  exact d.different r.1 (reconstruct d.ne (d.off y) (d.off x) p (d.data.valid x).2.2 h).symm

end SquarePeg.Mirror.Reading
