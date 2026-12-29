import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Basic

/-! A threshold for finitely many continuous tests on a connected set.
Several tests may vanish at once. No path through the set is required. -/
noncomputable section
namespace SquarePeg.AnchorCount
open Set Filter Topology

variable {α X : Type*} [TopologicalSpace X] {K : Set X}

theorem crossing (conn : IsPreconnected K) (s : Finset α) (f : α → X → ℝ)
    (cf : ∀ a ∈ s, ContinuousOn (f a) K) (k : ℕ) {p q : X}
    (hp : p ∈ K) (hq : q ∈ K)
    (start : k ≤ (s.filter fun a => 0 < f a p).card)
    (finish : (s.filter fun a => 0 ≤ f a q).card < k) :
    ∃ y ∈ K, (s.filter fun a => 0 < f a y).card < k ∧
      k ≤ (s.filter fun a => 0 ≤ f a y).card := by
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp conn
  let pos := fun x : K => s.filter fun a => 0 < f a x
  let weak := fun x : K => s.filter fun a => 0 ≤ f a x
  have cont (a) (ha : a ∈ s) : Continuous (fun x : K => f a x) :=
    continuousOn_iff_continuous_restrict.mp (cf a ha)
  let U := {x : K | k ≤ (pos x).card}
  let V := {x : K | (weak x).card < k}
  have ou : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    have stable : ∀ᶠ y : K in 𝓝 x, ∀ a ∈ pos x, 0 < f a y := by
      apply (eventually_all_finset _).mpr
      intro a ha
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp ha
      exact (isOpen_lt continuous_const (cont a mem)).mem_nhds h
    refine stable.mono ?_
    intro y hy
    have sub : pos x ⊆ pos y :=
      fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hy a ha⟩
    exact le_trans hx (Finset.card_le_card sub)
  have ov : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    let neg := s.filter fun a => f a x < 0
    have stable : ∀ᶠ y : K in 𝓝 x, ∀ a ∈ neg, f a y < 0 := by
      apply (eventually_all_finset _).mpr
      intro a ha
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp ha
      exact (isOpen_lt (cont a mem) continuous_const).mem_nhds h
    refine stable.mono ?_
    intro y hy
    have sub : weak y ⊆ weak x := by
      intro a ha
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨mem,le_of_not_gt fun e =>
        (not_lt_of_ge h) (hy a (Finset.mem_filter.mpr ⟨mem,e⟩))⟩
    exact lt_of_le_of_lt (Finset.card_le_card sub) hx
  by_contra missing
  have cover : (univ : Set K) ⊆ U ∪ V := by
    intro x _
    exact or_iff_not_imp_left.mpr fun hu => lt_of_not_ge fun hv =>
      missing ⟨x,x.property,lt_of_not_ge hu,hv⟩
  obtain ⟨x,_,hu,hv⟩ := isPreconnected_univ U V ou ov cover
    ⟨⟨p,hp⟩,mem_univ _,start⟩ ⟨⟨q,hq⟩,mem_univ _,finish⟩
  have sub : pos x ⊆ weak x := by
    intro a ha
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨mem,h.le⟩
  exact not_lt_of_ge (le_trans hu (Finset.card_le_card sub)) hv

theorem crossing_zero (conn : IsPreconnected K) (s : Finset α) (f : α → X → ℝ)
    (cf : ∀ a ∈ s, ContinuousOn (f a) K) (k : ℕ) {p q : X}
    (hp : p ∈ K) (hq : q ∈ K)
    (start : k ≤ (s.filter fun a => 0 < f a p).card)
    (finish : (s.filter fun a => 0 ≤ f a q).card < k) :
    ∃ y ∈ K, (s.filter fun a => 0 < f a y).card < k ∧
      k ≤ (s.filter fun a => 0 ≤ f a y).card ∧ ∃ a ∈ s, f a y = 0 := by
  obtain ⟨y,hy,l,r⟩ := crossing conn s f cf k hp hq start finish
  obtain ⟨a,ha,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le l r)
  obtain ⟨mem,h⟩ := Finset.mem_filter.mp ha
  exact ⟨y,hy,l,r,a,mem,le_antisymm
    (le_of_not_gt fun e => hn (Finset.mem_filter.mpr ⟨mem,e⟩)) h⟩

end SquarePeg.AnchorCount
