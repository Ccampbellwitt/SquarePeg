import SquarePeg.ActionTransfer

/-!
# A persistent band from two comparisons with the circle

A nonconstant composite at the low level, with a singleton final
space at the high level, detects a jump in the middle object.
The result survives a small interleaving of the middle object.
-/
noncomputable section
namespace SquarePeg.PegScale

universe u v w t
variable {X : Tower.{u}} {Y : Tower.{v}} {Z : Tower.{w}} {W : Tower.{t}}
variable {p q l r e d : ℝ}

def Jump (X : Tower) (p q : ℝ) : Prop :=
  ∃ h : p ≤ q, ¬ Function.Surjective (X.down h)

/-- A commuting square at just two levels suffices. -/
theorem jump_between (hpq : p ≤ q)
    (f : X.atLevel (p+e) → Y.atLevel p)
    (g : Y.atLevel p → Z.atLevel (p-e))
    (k : Y.atLevel q → Z.atLevel (q-e))
    (square : ∀ x, g (Y.down hpq x) =
      Z.down (sub_le_sub_right hpq e) (k x))
    (one : Subsingleton (Z.atLevel (q-e)))
    {x y : X.atLevel (p+e)} (diff : g (f x) ≠ g (f y)) : Jump Y p q := by
  refine ⟨hpq,fun full => ?_⟩
  obtain ⟨a,ha⟩ := full (f x)
  obtain ⟨b,hb⟩ := full (f y)
  exact diff (by rw [← ha,← hb,square,square,one.elim (k a) (k b)])


/-- The low-level difference must remain detectable across both
shifts of the comparison. The upper endpoint needs only one shift. -/
theorem Comparison.band (T : Comparison Y W d)
    (hd : 0 ≤ d) (h : p+d ≤ r) (hpr : p ≤ r-d)
    (f : X.atLevel (p+2*d+e) → Y.atLevel (p+2*d))
    (g : Y.atLevel p → Z.atLevel (p-e))
    (k : Y.atLevel (r-d) → Z.atLevel (r-d-e))
    (square : ∀ x, g (Y.down hpr x) =
      Z.down (sub_le_sub_right hpr e) (k x))
    (one : Subsingleton (Z.atLevel (r-d-e)))
    {x y : X.atLevel (p+2*d+e)}
    (diff : g (Y.down (show p ≤ p+2*d by linarith) (f x)) ≠
            g (Y.down (show p ≤ p+2*d by linarith) (f y))) :
    Jump W (p+d) r := by
  have hp : p+d+d ≤ p+2*d := by linarith
  have hr : r-d+d ≤ r := by linarith
  have key : ∀ a : W.atLevel r,
      g (T.back (le_refl (p+d)) (W.down h a)) =
      Z.down (sub_le_sub_right hpr e) (k (T.back hr a)) := by
    intro a
    rw [T.commute,← T.down_back hpr hr a,square]
  refine ⟨h,fun full => ?_⟩
  obtain ⟨a,ha⟩ := full (T.send hp (f x))
  obtain ⟨b,hb⟩ := full (T.send hp (f y))
  have hlow : p ≤ p+2*d := by linarith
  apply diff
  rw [← T.round hp (le_refl (p+d)) hlow (f x),← T.round hp (le_refl (p+d)) hlow (f y),
    ← ha,← hb,key,key,one.elim (k (T.back hr a)) (k (T.back hr b))]

theorem Jump.contact (J : Jump W l r) (P : ℝ → Prop)
    (clear : (∀ a, l ≤ a → a ≤ r → ¬P a) →
      ∀ h : l ≤ r, Function.Surjective (W.down h)) :
    ∃ a, l ≤ a ∧ a ≤ r ∧ P a := by
  obtain ⟨h,fail⟩ := J
  by_contra hn
  exact fail (clear (fun a ha hb H => hn ⟨a,ha,hb,H⟩) h)

/-- The separation bound for the two quadratic generators is
needed only outside one fixed neighborhood of the diagonal. -/
theorem quadratic_comparison {m b a h k : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hk : 0 ≤ k)
    (small : a*m ≤ b) (sep : 1/16 ≤ h → h ≤ m*k) :
    a*h ≤ b*k+a/16 := by
  by_cases hl : 1/16 ≤ h
  · have hh := mul_le_mul_of_nonneg_left (sep hl) ha.le
    have he := mul_le_mul_of_nonneg_right small hk
    linarith
  · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hl) ha.le
    linarith [mul_nonneg hb.le hk]

end SquarePeg.PegScale
