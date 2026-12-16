import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Incompatible colors of increasing chords at a transition

A chord of a color has a start and end of that color. The converse
is not needed. The endpoint sets may be open extensions of the
projections of strict samples.
-/

namespace SquarePeg.Exchange
open Set

private theorem exclude_other_color {S : Set ℝ} (hc : IsPreconnected S)
    (U : Bool → Set ℝ) (ho : ∀ c, IsOpen (U c))
    (dis : Disjoint (U false) (U true))
    (cover : S ⊆ U false ∪ U true) {c : Bool} {x : ℝ}
    (hx : x ∈ S) (hu : x ∈ U c) :
    ∀ y ∈ S, y ∉ U (!c) := by
  intro y hy hv
  have both : (S ∩ U false).Nonempty ∧ (S ∩ U true).Nonempty := by
    cases c
    · exact ⟨⟨x,hx,hu⟩,⟨y,hy,hv⟩⟩
    · exact ⟨⟨y,hy,hv⟩,⟨x,hx,hu⟩⟩
  obtain ⟨z,hz⟩ := hc _ _ (ho false) (ho true) cover both.1 both.2
  exact Set.disjoint_left.mp dis hz.2.1 hz.2.2

/-- A single straddling chord fixes the incoming start color and the
outgoing end color. Every increasing chord in the window uses at least
one of these two sets of endpoints, even if one endpoint is p. -/
theorem endpoint_colors (U V : Bool → Set ℝ)
    (ho : ∀ c, IsOpen (U c)) (hv : ∀ c, IsOpen (V c))
    (du : Disjoint (U false) (U true)) (dv : Disjoint (V false) (V true))
    {a p b : ℝ}
    (left : Ioo a p ⊆ U false ∪ U true)
    (right : Ioo p b ⊆ V false ∪ V true)
    (bridge : ∃ c, (Ioo a p ∩ U c).Nonempty ∧ (Ioo p b ∩ V c).Nonempty)
    (both : ∀ c, ∃ x ∈ U c, ∃ y ∈ V c, a < x ∧ x < y ∧ y < b) :
    False := by
  obtain ⟨c,⟨u,hu,hu'⟩,⟨v,hv',hv''⟩⟩ := bridge
  obtain ⟨x,hx,y,hy,ax,xy,yb⟩ := both (!c)
  rcases lt_or_ge x p with h|h
  · exact exclude_other_color isPreconnected_Ioo U ho du left hu hu' x ⟨ax,h⟩ hx
  · exact exclude_other_color isPreconnected_Ioo V hv dv right hv' hv'' y
      ⟨lt_of_le_of_lt h xy,yb⟩ hy

end SquarePeg.Exchange
