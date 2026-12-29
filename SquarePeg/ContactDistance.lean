import SquarePeg.InsideInterval

/-! Complementary contact marks are quantitatively separated when the
probe obeys the elementary signed-distance upper bound. -/
noncomputable section
namespace SquarePeg.Slanted
open Set Real Support Exchange SideIndex
open scoped unitInterval
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k τ : ℝ} {f : I → Position}

def reading (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : Position) :=
  probe ρ (γ p.2.1) (γ p.2.2)

theorem contact_distance {p q : Position} (d : Defining γ ρ)
    (upper : ∀ z, ∀ w ∈ range γ, ρ z ≤ ‖z - w‖)
    (a : FirstOn γ ρ p) (b : SecondOn γ ρ q)
    (ma : τ ≤ ‖reading γ ρ p‖) (mb : τ ≤ ‖reading γ ρ q‖) :
    (p.2.1 = q.2.1 → τ ≤ ‖γ q.2.2 - γ p.2.2‖) ∧
    (p.2.2 = q.2.2 → τ ≤ ‖γ q.2.1 - γ p.2.1‖) := by
  constructor
  · intro e
    have eq : reading γ ρ q = (ρ (first (γ q.2.1) (γ q.2.2)) : ℂ) := by
      apply Complex.ext
      · exact (probe_coords _ _ _).1
      · exact (probe_coords _ _ _).2.trans b.2
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos b.1] at mb
    have h := mb.trans (upper _ _ ((d.zero _).mp a.1))
    have r : first (γ q.2.1) (γ q.2.2) - first (γ p.2.1) (γ p.2.2) =
        Complex.I * (γ q.2.2 - γ p.2.2) := by rw [e]; unfold first; ring
    simpa only [r,norm_mul,Complex.norm_I,one_mul] using h
  · intro e
    have eq : reading γ ρ p = (ρ (second (γ p.2.1) (γ p.2.2)) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [reading,(probe_coords _ _ _).1,a.1]; simp
      · rw [reading,(probe_coords _ _ _).2]; simp
    rw [eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.2] at ma
    have h := ma.trans (upper _ _ ((d.zero _).mp b.2))
    have r : second (γ p.2.1) (γ p.2.2) - second (γ q.2.1) (γ q.2.2) =
        Complex.I * (γ q.2.1 - γ p.2.1) := by rw [e]; unfold second; ring
    simpa only [r,norm_mul,Complex.norm_I,one_mul] using h

theorem separated_passage (d : Defining γ ρ)
    (upper : ∀ z, ∀ w ∈ range γ, ρ z ≤ ‖z - w‖)
    (m : Motion k γ f) {a b : I}
    (ends : (FirstOn γ ρ (f a) ∧ SecondOn γ ρ (f b)) ∨
      (SecondOn γ ρ (f a) ∧ FirstOn γ ρ (f b)))
    (ma : τ ≤ ‖reading γ ρ (f a)‖) (mb : τ ≤ ‖reading γ ρ (f b)‖) :
    τ ≤ ‖(γ (f b).2.2 - γ (f b).2.1) - (γ (f a).2.2 - γ (f a).2.1)‖ := by
  have aux (u v : I) (p : FirstOn γ ρ (f u)) (q : SecondOn γ ρ (f v))
      (h : τ ≤ ‖reading γ ρ (f u)‖) (j : τ ≤ ‖reading γ ρ (f v)‖) :
      τ ≤ ‖(γ (f v).2.2 - γ (f v).2.1) - (γ (f u).2.2 - γ (f u).2.1)‖ := by
    have r := contact_distance d upper p q h j
    rcases m.2.2.2.2 with l|l
    · have e := (l u).trans (l v).symm
      rw [e,sub_sub_sub_cancel_right]
      exact r.1 e
    · have e := (l u).trans (l v).symm
      rw [e,sub_sub_sub_cancel_left,norm_sub_rev]
      exact r.2 e
  rcases ends with h|h
  · exact aux a b h.1 h.2 ma mb
  · rw [norm_sub_rev]
    exact aux b a h.2 h.1 mb ma

end SquarePeg.Slanted
