import SquarePeg.NestedShield

/-! Adjoin another hit to every configuration of an existing compact connected matching. -/
noncomputable section
namespace SquarePeg.Nested
open Set
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {g : X → ℂ} {f : Y → ℂ}

theorem Projects.extend [CompactSpace Y] [ConnectedSpace Y] {Z : Type*} [MetricSpace Z]
    {S : Set (X × Z)} (b : Projects S) (s : Shields g f) {w : ℂ}
    (d : 0 ≤ w.re) (n : w ≠ 0) :
    ∃ T : Set (X × Y × Z), Projects T ∧
      (∀ p ∈ T, (p.1,p.2.2) ∈ S ∧ Beyond (g p.1) (f p.2.1) w) ∧
      ∀ p ∈ S, ∃ y, (p.1,y,p.2) ∈ T := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp b.compact
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp b.connected
  let p := fun a : S => a.val.1
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have on : Function.Surjective p := by
    intro x
    obtain ⟨y,h⟩ := b.onto x
    exact ⟨⟨(x,y),h⟩,rfl⟩
  obtain ⟨A,k,h⟩ := (s.pull p cp on).ray_hits continuous_const (fun _ => d) (fun _ => n)
  let B := fun a : S × Y => (a.1.val.1,a.2,a.1.val.2)
  have c : Continuous B :=
    (cp.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
  have onto (x) (m : x ∈ S) : ∃ y, (x.1,y,x.2) ∈ B '' A := by
    obtain ⟨y,hy⟩ := k.onto ⟨x,m⟩
    exact ⟨y,_,hy,rfl⟩
  refine ⟨_,⟨k.compact.image c,k.connected.image B c.continuousOn,?_⟩,?_,onto⟩
  · intro x
    obtain ⟨y,hy⟩ := b.onto x
    obtain ⟨v,hv⟩ := onto _ hy
    exact ⟨(v,y),hv⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.1.property,h _ hx⟩

end SquarePeg.Nested
