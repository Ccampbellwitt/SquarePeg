import SquarePeg.TipPatch

/-! A localized zero test between two walls on a connected family. -/
noncomputable section
namespace SquarePeg.TipWalls
open Set InvariantFour

/-- The sign follows the second coordinate for positive test, the first
for negative test, and their common sign whenever both agree strictly. -/
def separator (x y f : Four → ℝ) (p : Four) : ℝ :=
  max (min (x p) (y p)) (max (min (x p) (-f p)) (min (y p) (f p)))

variable {S : Set Four} {x y f : Four → ℝ}

theorem continuous_separator (cx : ContinuousOn x S) (cy : ContinuousOn y S)
    (cf : ContinuousOn f S) : ContinuousOn (separator x y f) S :=
  by
    rw [continuousOn_iff_continuous_restrict] at cx cy cf ⊢
    exact (cx.min cy).max ((cx.min cf.neg).max (cy.min cf))

theorem separator_zero {p : Four} (hx : x p = 0 → 0 < f p)
    (hy : y p = 0 → f p < 0) :
    separator x y f p = 0 ↔ f p = 0 ∧ x p * y p < 0 := by
  constructor
  · intro hz
    have hn : ¬ separator x y f p < 0 := by rw [hz]; exact lt_irrefl _
    have hp : ¬ 0 < separator x y f p := by rw [hz]; exact lt_irrefl _
    simp only [separator, max_lt_iff, min_lt_iff, lt_max_iff, lt_min_iff] at hn hp
    have hf : f p = 0 := by
      rcases lt_trichotomy (f p) 0 with h|h|h
      · rcases lt_trichotomy (x p) 0 with a|a|a
        · exact (hn ⟨Or.inl a, Or.inl a, Or.inr h⟩).elim
        · exact ((not_le.mpr h) (hx a).le).elim
        · exact (hp (Or.inr (Or.inl ⟨a, neg_pos.mpr h⟩))).elim
      · exact h
      · rcases lt_trichotomy (y p) 0 with a|a|a
        · exact (hn ⟨Or.inr a, Or.inr (neg_neg_of_pos h), Or.inl a⟩).elim
        · exact ((not_le.mpr h) (hy a).le).elim
        · exact (hp (Or.inr (Or.inr ⟨a,h⟩))).elim
    refine ⟨hf,?_⟩
    rcases lt_trichotomy (x p) 0 with a|a|a
    · rcases lt_trichotomy (y p) 0 with b|b|b
      · exact (hn ⟨Or.inl a, Or.inl a, Or.inl b⟩).elim
      · exact ((hy b).ne hf).elim
      · exact mul_neg_of_neg_of_pos a b
    · exact ((hx a).ne hf.symm).elim
    · rcases lt_trichotomy (y p) 0 with b|b|b
      · exact mul_neg_of_pos_of_neg a b
      · exact ((hy b).ne hf).elim
      · exact (hp (Or.inl ⟨a,b⟩)).elim
  · rintro ⟨he,hm⟩
    unfold separator
    rw [he, neg_zero]
    rcases mul_neg_iff.mp hm with ⟨a,b⟩|⟨a,b⟩
    · rw [min_eq_right (b.trans a).le, min_eq_right a.le, min_eq_left b.le,
        max_eq_left b.le, max_eq_right b.le]
    · rw [min_eq_left (a.trans b).le, min_eq_left a.le, min_eq_right b.le,
        max_eq_right a.le, max_eq_right a.le]

theorem mixed (ks : IsConnected S)
    (cx : ContinuousOn x S) (cy : ContinuousOn y S) (cf : ContinuousOn f S)
    (h₁ : ∀ p ∈ S, x p = 0 → 0 < f p) (h₂ : ∀ p ∈ S, y p = 0 → f p < 0)
    (lo : ∃ p ∈ S, x p < 0 ∧ y p < 0) (hi : ∃ p ∈ S, 0 < x p ∧ 0 < y p) :
    ∃ p ∈ S, f p = 0 ∧ x p * y p < 0 := by
  obtain ⟨a,ha,ax,ay⟩ := lo
  obtain ⟨b,hb,bx,by'⟩ := hi
  have l : separator x y f a < 0 :=
    max_lt (lt_of_le_of_lt (min_le_left _ _) ax)
      (max_lt (lt_of_le_of_lt (min_le_left _ _) ax) (lt_of_le_of_lt (min_le_left _ _) ay))
  have h : 0 < separator x y f b := (lt_min bx by').trans_le (le_max_left _ _)
  obtain ⟨p,hp,he⟩ := ks.isPreconnected.intermediate_value ha hb
    (continuous_separator cx cy cf) (show 0 ∈ Icc _ _ from ⟨l.le,h.le⟩)
  exact ⟨p,hp,(separator_zero (h₁ p hp) (h₂ p hp)).mp he⟩

end SquarePeg.TipWalls
end
