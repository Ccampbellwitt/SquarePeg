import SquarePeg.TipOrder

/-!
# A common limiting point for two incompatible exterior families

The three alternatives correspond to equal types, the two different
acute types, and one acute with one diagonal. The traces can depend
on each comparison and each translate. No common parametrization of
the two families is assumed.
-/
namespace SquarePeg.Tip

variable {a h b g : ℝ}

theorem same_type (over : Opposed a h b g) (ord : Parallel a h b g)
    (ret : Apart (back a h) (back b g)) : Shared a h b g := by
  by_contra ne
  obtain ⟨j,lo,hi⟩ := over.overlap ne
  rcases ord.ordered ne j with ⟨t,u⟩|⟨t,u⟩
  · exact ret.interlace 0 j (by simpa using u) (by simpa using lo) (by simpa using t)
  exact ret.symm.interlace j 0 (by simpa using u) (by simpa using hi) (by simpa using t)

theorem two_acute (over : Opposed a h b g)
    (one : Apart (back b g) (reverse a h))
    (two : Apart (back a h) (forward b g))
    (ret : Apart (back a h) (back b g)) : Shared a h b g := by
  by_contra ne
  obtain ⟨j,lo,hi⟩ := over.overlap ne
  have h₁ : h < g+j := by
    rcases lt_or_gt_of_ne (show h ≠ g+j from fun e => ne ⟨j,.inr (.inr (.inr e))⟩) with e|e
    · exact e
    unfold reverse at one
    exact False.elim (one.straddle (j+1) 0 (by push_cast; linarith) (by push_cast; linarith))
  have h₂ : a < b+j := by
    rcases lt_or_gt_of_ne (show a ≠ b+j from fun e => ne ⟨j,.inl e⟩) with e|e
    · exact e
    unfold forward at two
    exact False.elim (two.straddle 0 j (by simpa using hi) (by simpa using e))
  exact ret.interlace 0 j (by simpa using h₁) (by simpa using lo) (by simpa using h₂)

theorem acute_diagonal (over : Opposed a h b g) (ord : Parallel a h b g)
    (one : Apart (back a h) (forward b g))
    (two : Apart (back a h) (reverse b g)) : Shared a h b g := by
  by_contra ne
  obtain ⟨j,lo,hi⟩ := over.overlap ne
  rcases ord.ordered ne j with ⟨_,u⟩|⟨t,_⟩
  · unfold reverse at two
    exact two.straddle 0 (j-1) (by push_cast; linarith) (by push_cast; linarith)
  unfold forward at one
  exact one.straddle 0 j (by simpa using hi) (by simpa using t)

/-- The possible pairs of projection tests, after changing the order
of the two families if needed. A return on the upper boundary can
be written as a lower one by transposing the chord. -/
inductive Comparison (a h b g : ℝ) : Prop where
  | same (ord : Parallel a h b g) (ret : Apart (back a h) (back b g))
  | acute (one : Apart (back b g) (reverse a h))
      (two : Apart (back a h) (forward b g)) (ret : Apart (back a h) (back b g))
  | mixed (ord : Parallel a h b g) (one : Apart (back a h) (forward b g))
      (two : Apart (back a h) (reverse b g))

/-- Actual equality on the curve. The conclusion does not identify
any pair of positive-size triangles at the limiting point. -/
theorem shared_tip {γ : ℝ → ℂ} (per : Function.Periodic γ 1)
    (over : Opposed a h b g) (tests : Comparison a h b g) :
    γ a = γ b ∨ γ a = γ g ∨ γ h = γ b ∨ γ h = γ g := by
  apply Shared.common per
  cases tests with
  | same p q => exact same_type over p q
  | acute p q r => exact two_acute over p q r
  | mixed p q r => exact acute_diagonal over p q r

end SquarePeg.Tip
