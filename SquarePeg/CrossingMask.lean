import SquarePeg.ArcSeparation
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

/-! # Detecting parameter crossings by continuous masks

The parameter space is the unit interval. Only the tested locus needs
to be compact, while the mask is defined on the entire product.
-/

namespace SquarePeg.CrossingMask
open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X] {Z : Set (I × X)}

def Crosses (Z : Set (I × X)) : Prop :=
  ∃ S ⊆ Z, IsCompact S ∧ IsConnected S ∧ ∀ t : I, ∃ x, (t,x) ∈ S

/-- A compact connected witness need only meet the two end faces. -/
theorem crosses_of_ends {S : Set (I × X)} (hs : S ⊆ Z)
    (cs : IsCompact S) (ks : IsConnected S)
    {p q : I × X} (hp : p ∈ S) (hq : q ∈ S) (h0 : p.1 = 0) (h1 : q.1 = 1) :
    Crosses Z := by
  refine ⟨S,hs,cs,ks,?_⟩
  intro t
  have ht : t ∈ Icc p.1 q.1 := by
    rw [h0,h1]
    exact ⟨t.property.1,t.property.2⟩
  obtain ⟨⟨s,x⟩,h,e⟩ := ks.isPreconnected.intermediate_value hp hq
    continuous_fst.continuousOn ht
  change s = t at e
  subst s
  exact ⟨x,h⟩

/-- If no component crosses, a continuous function can have the full
boundary values and still omit every intermediate value on the locus. -/
theorem mask (hz : IsCompact Z) (hn : ¬ Crosses Z) :
    ∃ f : I × X → ℝ, Continuous f ∧ (∀ x, f (0,x) = 0) ∧ (∀ x, f (1,x) = 1) ∧
      (∀ p ∈ Z, f p = 0 ∨ f p = 1) ∧ (∀ p, f p ∈ Icc (0:ℝ) 1) := by
  classical
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz
  let L : Set Z := {x | x.val.1 = 0}
  let R : Set Z := {x | x.val.1 = 1}
  have hL : IsClosed L := isClosed_eq continuous_subtype_val.fst continuous_const
  have hR : IsClosed R := isClosed_eq continuous_subtype_val.fst continuous_const
  obtain ⟨V,hV,hl,hr⟩ := (OuterArc.clopen_separation_iff hL hR).mpr (by
    intro x hx
    refine disjoint_left.mpr ?_
    intro y hy h1
    apply hn
    refine crosses_of_ends (S := Subtype.val '' connectedComponent x)
      (p := x.val) (q := y.val) ?_
      (isClosed_connectedComponent.isCompact.image continuous_subtype_val)
      (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
      ⟨x,mem_connectedComponent,rfl⟩ ⟨y,hy,rfl⟩ hx h1
    rintro _ ⟨z,_,rfl⟩
    exact z.property)
  let F : Set (I × X) := {p | p.1 = 0} ∪ (Subtype.val '' V)
  let H : Set (I × X) := {p | p.1 = 1} ∪ (Subtype.val '' Vᶜ)
  have hF : IsClosed F := (isClosed_eq continuous_fst continuous_const).union
    (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hH : IsClosed H := (isClosed_eq continuous_fst continuous_const).union
    (hV.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hd : Disjoint F H := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    rcases hp with h0 | ⟨x,hx,rfl⟩
    · change p.1 = 0 at h0
      rcases hq with h1 | ⟨y,hy,rfl⟩
      · change p.1 = 1 at h1
        have e := congrArg (fun t : I => (t : ℝ)) (h0.symm.trans h1)
        exact zero_ne_one (show (0:ℝ) = 1 from e)
      · exact hy (hl h0)
    · rcases hq with h1 | ⟨y,hy,e⟩
      · exact disjoint_left.mp hr hx h1
      · have he : y = x := Subtype.ext e
        subst y
        exact hy hx
  obtain ⟨f,hf,hg,hb⟩ := exists_continuous_zero_one_of_isClosed hF hH hd
  refine ⟨f,f.continuous,fun x => hf (show (0,x) ∈ F from Or.inl rfl),
    fun x => hg (show (1,x) ∈ H from Or.inl rfl),?_,hb⟩
  intro p hp
  by_cases hv : (⟨p,hp⟩ : Z) ∈ V
  · exact Or.inl (hf (show p ∈ F from Or.inr ⟨⟨p,hp⟩,hv,rfl⟩))
  · exact Or.inr (hg (show p ∈ H from Or.inr ⟨⟨p,hp⟩,hv,rfl⟩))

/-- A single continuous section suffices for a crossing. -/
theorem crosses_of_section {u : I → X} (hu : Continuous u)
    (hs : ∀ t, (t,u t) ∈ Z) : Crosses Z := by
  let g : I → I × X := fun t => (t,u t)
  have hg : Continuous g := continuous_id.prodMk hu
  refine ⟨range g,?_,isCompact_range hg,isConnected_range hg,fun t => ⟨u t,t,rfl⟩⟩
  rintro _ ⟨t,rfl⟩
  exact hs t

theorem crosses_constant_iff (T : Set X) :
    Crosses {p : I × X | p.2 ∈ T} ↔ T.Nonempty := by
  constructor
  · rintro ⟨S,hS,_,_,h⟩
    obtain ⟨x,hx⟩ := h 0
    exact ⟨x,hS hx⟩
  · rintro ⟨x,hx⟩
    exact crosses_of_section (u := fun _ => x) continuous_const (fun _ => hx)

end SquarePeg.CrossingMask
