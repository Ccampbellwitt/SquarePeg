import SquarePeg.RootProjection

/-! # Synchronizing two dense lists of cuts

A cumulative count below both cuts equals one of its marginals
away from the diagonal. Local constancy in the second cut, with the
first held fixed, synchronizes the two marginal transition sets.
The two cut lists need not intersect.
-/

namespace SquarePeg.Exchange
open Set

/-- Both values occur on the given cuts arbitrarily close to p. -/
def CutChange (D : Set ℝ) (P : ℝ → Bool) (p : ℝ) : Prop :=
  ∀ b : Bool, p ∈ closure {x | x ∈ D ∧ P x = b}

/-- A nonconstant binary count on a dense list has a transition. -/
theorem cut_change {D : Set ℝ} (hd : Dense D) {P : ℝ → Bool}
    (both : ∀ b : Bool, ∃ x ∈ D, P x = b) : ∃ p, CutChange D P p := by
  let U := {x | x ∈ D ∧ P x = false}
  let V := {x | x ∈ D ∧ P x = true}
  have un : U ∪ V = D := by
    ext x
    exact ⟨fun h => h.elim And.left And.left, fun h => by
      cases e : P x
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr ⟨h,e⟩⟩
  have cov : (univ : Set ℝ) ⊆ closure U ∪ closure V := by
    rw [← closure_union, un, hd.closure_eq]
  obtain ⟨a,ha,ea⟩ := both false
  obtain ⟨b,hb,eb⟩ := both true
  have hx : (closure U ∩ closure V).Nonempty := by
    by_contra h
    have dis : univ ∩ (closure U ∩ closure V) = ∅ := by
      rw [univ_inter]
      exact not_nonempty_iff_eq_empty.mp h
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_univ : IsPreconnected (univ : Set ℝ)) _ _
      isClosed_closure isClosed_closure cov dis with hu|hv
    · exact h ⟨b,hu (mem_univ b),subset_closure ⟨hb,eb⟩⟩
    · exact h ⟨a,subset_closure ⟨ha,ea⟩,hv (mem_univ a)⟩
  obtain ⟨p,hp,hp'⟩ := hx
  exact ⟨p,fun b => by cases b; exact hp; exact hp'⟩

/-- Every first transition is a second transition. The radius for
constancy of F can depend on the particular first cut. -/
theorem cut_change_transfer {D E : Set ℝ} (he : Dense E) {P Q : ℝ → Bool}
    (F : ℝ → ℝ → Bool)
    (left : ∀ x ∈ D, ∀ y ∈ E, x < y → F x y = P x)
    (right : ∀ x ∈ D, ∀ y ∈ E, y < x → F x y = Q y)
    (stable : ∀ x ∈ D, ∃ l r, x ∈ Ioo l r ∧
      ∀ y ∈ E ∩ Ioo l r, ∀ z ∈ E ∩ Ioo l r, F x y = F x z)
    {p : ℝ} (hp : CutChange D P p) : CutChange E Q p := by
  intro b
  apply mem_closure_iff.mpr
  intro U hu hpu
  obtain ⟨x,hxu,hxd,hxb⟩ := mem_closure_iff.mp (hp b) U hu hpu
  obtain ⟨l,r,hx,hf⟩ := stable x hxd
  obtain ⟨a,c,hac,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hu.inter isOpen_Ioo).mem_nhds (show x ∈ U ∩ Ioo l r from ⟨hxu,hx⟩))
  obtain ⟨y,hy,hy'⟩ := he.exists_between hac.1
  obtain ⟨z,hz,hz'⟩ := he.exists_between hac.2
  have uy := inc (show y ∈ Ioo a c from ⟨hy'.1,hy'.2.trans hac.2⟩)
  have uz := inc (show z ∈ Ioo a c from ⟨hac.1.trans hz'.1,hz'.2⟩)
  exact ⟨y,uy.1,hy,(right x hxd y hy hy'.2).symm.trans
    ((hf y ⟨hy,uy.2⟩ z ⟨hz,uz.2⟩).trans ((left x hxd z hz hz'.1).trans hxb))⟩

end SquarePeg.Exchange
