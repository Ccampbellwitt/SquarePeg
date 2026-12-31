import SquarePeg.SpiralCancellation

/-! # Nested triangle transport at the spiral
The degree and interval enumeration are external inputs.
-/

namespace SquarePeg.NestedTransport
open Set

theorem same_first {A B D C : ℂ}
    (g : C-A = Complex.I*(B-A)) (h : C-A = Complex.I*(D-A)) : B = D := by
  exact sub_left_inj.mp (mul_left_cancel₀ Complex.I_ne_zero (g.symm.trans h))

theorem same_second {A D B C : ℂ}
    (g : C-A = Complex.I*(B-A)) (h : C-D = Complex.I*(B-D)) : A = D := by
  have e : (1-Complex.I)*(A-D) = 0 := by linear_combination h - g
  have nz : (1-Complex.I) ≠ 0 := by
    intro z
    have k := congrArg Complex.re z
    simp at k
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)

/-- Opposite signs prevent loss of nesting at a shared endpoint. -/
theorem strict_order {A B U V C : ℂ} (f : ℂ → ℝ)
    (g : C-A = Complex.I*(B-A)) (h : C-U = Complex.I*(V-U))
    (p : f (C+B-A) < 0) (q : 0 < f (C+V-U)) :
    A ≠ U ∧ B ≠ V := by
  constructor
  · intro e
    subst U
    have d := same_first g h
    subst V
    exact lt_asymm p q
  · intro e
    subst V
    have d := same_second g h
    subst U
    exact lt_asymm p q

theorem same_side {a b c d : ℤ} (l : a+b = 0) (r : c+d = 0) (jump : c-a = -1) :
    (a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0) := by omega

theorem pivot_exit {K : Type*} [MetricSpace K] [CompactSpace K]
    {source left right : Set K}
    (cs : IsClosed source) (cl : IsClosed left) (cr : IsClosed right)
    (q : Set K → ℤ)
    (src : ∀ U, IsClopen U → source ⊆ U → Disjoint U left → Disjoint U right → q U = -1)
    (zero : ∀ U, IsClopen U → q U = 0) :
    ∃ S : Set K, IsCompact S ∧ IsConnected S ∧ (source ∩ S).Nonempty ∧
      ((left ∩ S).Nonempty ∨ (right ∩ S).Nonempty) := by
  have win : ∀ U, IsClopen U → source ⊆ U → Disjoint U (left ∪ right) → q U = -1 := by
    intro U op ss h
    exact src U op ss (h.mono_right subset_union_left) (h.mono_right subset_union_right)
  obtain ⟨S,a,b,c,x,hx,h⟩ := SpiralCancellation.transport cs (cl.union cr)
    q (-1) (by decide) win zero
  refine ⟨S,a,b,c,?_⟩
  rcases hx with h₁ | h₂
  · exact Or.inl ⟨x,h₁,h⟩
  · exact Or.inr ⟨x,h₂,h⟩

theorem pivot_geometry {A C : ℂ} (g : C-A = Complex.I*(0-A)) :
    C = (1-Complex.I)*A ∧ C-A = -Complex.I*A ∧ ‖C‖^2 = 2*‖A‖^2 := by
  have e : C = (1-Complex.I)*A := by linear_combination g
  refine ⟨e, by linear_combination g, ?_⟩
  have t : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    norm_num [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e, norm_mul, mul_pow, t]

theorem lifted_rise {x y : ℝ} (turn : y-x = 405) : y-x-180 = 225 := by linarith

theorem radial_return {a c u d : ℝ} (ha : 0 < a) (hc : c^2 = 2*a^2)
    (hp : 0 < c) (hu : u < 1) (hd : d ≤ u*a) :
    d < a ∧ a < c := by
  constructor <;> nlinarith

theorem turning_obstruction {K u s : ℝ} (ku : K*u ≥ 1+u)
    (k₁ : K*s ≥ 1) (k₂ : K*(Real.sqrt 2-s) ≥ 1+u) (pos : 0 < u) :
    207/100 < K := by
  by_contra! small
  have k : 1 < K := by nlinarith
  have sq : Real.sqrt 2 ≤ 1415/1000 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have sc : K * Real.sqrt 2 ≤ (207/100)*(1415/1000) :=
    mul_le_mul small sq (Real.sqrt_nonneg _) (by norm_num)
  nlinarith

theorem cap_floor {A C : ℂ} (h : 4*‖A‖ < 3*‖C‖) : ‖C‖/4 < ‖C-A‖ := by
  linarith [norm_sub_norm_le C A]

end SquarePeg.NestedTransport
