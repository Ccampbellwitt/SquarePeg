import SquarePeg.ContactPasting

/-! A continuous real sign separating exchanged components, with extension
from a closed invariant subset. -/

namespace SquarePeg.Exchange

open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A compact involution with no invariant component admits an odd selector. -/
theorem swap_selector (s : X → X) (hs : Continuous s) (hi : Function.Involutive s)
    (hsep : ∀ x, s x ∉ connectedComponent x) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f (s x) = -f x) ∧ ∀ x, f x ≠ 0 := by
  classical
  let P := fun S : Set X => ∃ V : Set X, IsClopen V ∧ S ⊆ V ∧
    (∀ x, s x ∈ V ↔ x ∈ V) ∧ ∃ f : X → ℝ, Continuous f ∧
      (∀ x, f (s x) = -f x) ∧ ∀ x ∈ V, f x ≠ 0
  have h : P univ := by
    apply isCompact_univ.induction_on (p := P)
    · exact ⟨∅, isClopen_empty, Subset.rfl, fun _ => Iff.rfl, fun _ => 0,
        continuous_const, fun _ => neg_zero.symm, fun _ hx => hx.elim⟩
    · rintro S T hst ⟨V,hV,ht,rest⟩
      exact ⟨V,hV,hst.trans ht,rest⟩
    · rintro S T ⟨V,hV,hS,hv,f,hf,ha,hb⟩ ⟨W,hW,hT,hw,g,hg,hc,hd⟩
      refine ⟨V ∪ W,hV.union hW,union_subset_union hS hT,?_,V.piecewise f g,
        Continuous.piecewise ?_ hf hg,?_,?_⟩
      · intro x
        exact or_congr (hv x) (hw x)
      · simp [hV.frontier_eq]
      · intro x
        by_cases hx : x ∈ V <;> simp [Set.piecewise, hv x, hx, ha, hc]
      · intro x hx
        by_cases hx' : x ∈ V
        · simpa [Set.piecewise, hx'] using hb x hx'
        · simpa [Set.piecewise, hx'] using hd x (hx.resolve_left hx')
    · intro x _
      obtain ⟨V,hV,hx,hsub⟩ := RelativePhase.clopen_neighborhood (x := x)
        (isClosed_singleton (x := s x)).isOpen_compl (by
          intro y hy he
          exact hsep x ((show y = s x from he) ▸ hy))
      let U := V ∩ (s ⁻¹' V)ᶜ
      have hu : IsClopen U := hV.inter (hV.preimage hs).compl
      have hux : x ∈ U := ⟨hx, fun h => hsub h rfl⟩
      let g := V.piecewise (fun _ => (1 : ℝ)) (fun _ => 0)
      have hg : Continuous g :=
        Continuous.piecewise (by simp [hV.frontier_eq]) continuous_const continuous_const
      refine ⟨U, mem_nhdsWithin_of_mem_nhds (hu.isOpen.mem_nhds hux),
        U ∪ s ⁻¹' U,hu.union (hu.preimage hs),subset_union_left,?_,
        fun y => g y - g (s y), hg.sub (hg.comp hs),?_,?_⟩
      · intro y
        simp only [mem_union, mem_preimage, hi y, or_comm]
      · intro y
        simp [hi y]
      · rintro y (hy | hy)
        · have hn : s y ∉ V := hy.2
          simp [g, Set.piecewise, hy.1, hn]
        · have hm : s y ∈ U := hy
          have hn : s (s y) ∉ V := hm.2
          rw [hi y] at hn
          simp [g, Set.piecewise, hm.1, hn]
  obtain ⟨V,_,hv,_,f,hf,ha,hb⟩ := h
  exact ⟨f,hf,ha,fun x => hb x (hv (mem_univ _))⟩

/-- The extension is odd everywhere and nonzero on the invariant set. -/
theorem swap_selector_closed (s : X → X) (hs : Continuous s) (hi : Function.Involutive s)
    {A : Set X} (hA : IsClosed A) (hstable : ∀ x ∈ A, s x ∈ A)
    (hsep : ∀ x : A, (⟨s x, hstable x x.property⟩ : A) ∉ connectedComponent x) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f (s x) = -f x) ∧ ∀ x ∈ A, f x ≠ 0 := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let r : A → A := fun x => ⟨s x, hstable x x.property⟩
  have hr : Continuous r := (hs.comp continuous_subtype_val).subtype_mk _
  obtain ⟨f,hf,ha,hb⟩ := swap_selector r hr (fun x => Subtype.ext (hi x)) hsep
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hA (⟨f,hf⟩ : C(A,ℝ))
  have he : ∀ x : A, g x = f x := fun x => DFunLike.congr_fun hg x
  refine ⟨fun x => g x - g (s x), g.continuous.sub (g.continuous.comp hs),?_,?_⟩
  · intro x
    simp [hi x]
  · intro x hx
    let y : A := ⟨x,hx⟩
    change g y - g (r y) ≠ 0
    rw [he, he, ha]
    exact sub_ne_zero.mpr (fun h => hb y (by linarith))

end SquarePeg.Exchange
