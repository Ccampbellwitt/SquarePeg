import SquarePeg.ExchangeChord

/-!
# A fixed anchor forces a square

At a point maximizing distance from the anchor, only the completion
rotating around the anchor can stay in the compact set.
-/

namespace SquarePeg.Exchange

theorem square_of_fixed_anchor {G : Set ℂ} (hc : IsCompact G) {a J : ℂ}
    (ha : a ∈ G) (hne : ∃ x ∈ G, x ≠ a) (hJ : J ^ 2 = -1) (hr : J.re = 0)
    (h : ∀ x ∈ G, a + J * (x - a) ∈ G ∨ x + J * (x - a) ∈ G) :
    ∃ v : ℂ, v ≠ 0 ∧ a + v ∈ G ∧ a + J * v ∈ G ∧
      a - v ∈ G ∧ a - J * v ∈ G := by
  have hn : Complex.normSq J = 1 := by
    have hh := congrArg Complex.re hJ
    simp [pow_two, Complex.mul_re, hr] at hh
    rw [Complex.normSq_apply, hr]
    linarith
  have hp : Complex.normSq (1 + J) = 2 := by
    simp [Complex.normSq_apply, hr] at hn ⊢
    linarith
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn (Set.nonempty_of_mem ha)
    (show ContinuousOn (fun y : ℂ => Complex.normSq (y - a)) G by fun_prop)
  obtain ⟨y,hy,hya⟩ := hne
  have hpos : 0 < Complex.normSq (x - a) :=
    lt_of_lt_of_le (Complex.normSq_pos.mpr (sub_ne_zero.mpr hya)) (hm hy)
  have rot (v : ℂ) (hv : a + v ∈ G)
      (he : Complex.normSq v = Complex.normSq (x - a)) :
      a + J * v ∈ G ∧ Complex.normSq (J * v) = Complex.normSq (x - a) := by
    refine ⟨?_, by rw [Complex.normSq_mul, hn, one_mul, he]⟩
    have hh := h _ hv
    rw [add_sub_cancel_left] at hh
    rcases hh with h1 | h2
    · exact h1
    · have hi : Complex.normSq (a + v + J * v - a) ≤ Complex.normSq (x - a) := hm h2
      rw [show a + v + J * v - a = (1 + J) * v by ring,
        Complex.normSq_mul, hp, he] at hi
      linarith
  let v := x - a
  have hv : a + v ∈ G := by simpa [v] using hx
  obtain ⟨h1,e1⟩ := rot v hv rfl
  obtain ⟨h2,e2⟩ := rot _ h1 e1
  have hjv : J * (J * v) = -v := by rw [← mul_assoc, ← pow_two, hJ, neg_one_mul]
  rw [hjv] at h2 e2
  have h3 := (rot _ h2 e2).1
  exact ⟨v, Complex.normSq_pos.mp hpos, hv, h1,
    by simpa [sub_eq_add_neg] using h2, by simpa [sub_eq_add_neg] using h3⟩

end SquarePeg.Exchange
