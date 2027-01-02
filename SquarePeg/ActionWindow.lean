import SquarePeg.ActionContacts

/-!
# The contact implication with an action interval

The geometric input associates a polygonal square to a failure of
surjectivity in the prescribed interval. The two circle computations,
positive comparison and smoothing are explicit hypotheses.
-/
noncomputable section
namespace SquarePeg.PegScale
open Hollow

universe u v w t

/-- The four towers are the two circle comparisons, an intermediate
curve, and a close approximation. All group computations are supplied
as data. Only a single cohomological degree is used. -/
structure Window where
  left : Tower.{u}
  middle : Tower.{v}
  right : Tower.{w}
  approx : Tower.{t}
  p : ℝ
  r : ℝ
  d : ℝ
  e : ℝ
  inter : Comparison middle approx d
  hd : 0 ≤ d
  h : p+d ≤ r
  f : left.atLevel (p+2*d+e) → middle.atLevel (p+2*d)
  g : middle.atLevel p → right.atLevel (p-e)
  k : middle.atLevel (r-d) → right.atLevel (r-d-e)
  square : ∀ x, g (middle.down (show p ≤ r-d by linarith) x) =
    right.down (show p-e ≤ r-d-e by linarith) (k x)
  one : Subsingleton (right.atLevel (r-d-e))
  diff : ∃ x y, g (middle.down (show p ≤ p+2*d by linarith) (f x)) ≠
    g (middle.down (show p ≤ p+2*d by linarith) (f y))

theorem Window.detect (A : Window) : Jump A.approx (A.p+A.d) A.r := by
  obtain ⟨x,y,hxy⟩ := A.diff
  exact A.inter.band A.hd A.h (by linarith [A.h]) A.f A.g A.k A.square A.one hxy

variable {S : Set V} {M : ℝ → ℝ} {a d r : ℝ}

structure Test (S : Set V) (mesh a : ℝ) (M : ℝ → ℝ) extends Window where
  contact : ℝ → Prop
  clear : (∀ s, p+d ≤ s → s ≤ r → ¬contact s) →
    ∀ h : p+d ≤ r, Function.Surjective (approx.down h)
  read : ∀ s, p+d ≤ s → s ≤ r → contact s → Nonempty (Charged S mesh a M)

theorem Test.charged (T : Test S d a M) : Nonempty (Charged S d a M) := by
  obtain ⟨s,h₁,h₂,h₃⟩ := T.detect.contact T.contact T.clear
  exact T.read s h₁ h₂ h₃

theorem relative_of_windows (hc : IsCompact S) (ha : 0 < a)
    (hm : Fades M) (tests : ∀ c : ℝ, 0 < c →
      ∃ d : ℝ, 0 < d ∧ d < c ∧ Nonempty (Test S d a M)) (hr : 0 < r) :
    Relative S r := by
  apply relative_of_mesh hc ha hm _ hr
  intro c h
  obtain ⟨b,hb,hb',⟨T⟩⟩ := tests c h
  exact ⟨b,hb,hb',T.charged⟩

end SquarePeg.PegScale
