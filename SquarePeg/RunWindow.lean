import SquarePeg.JumpSupport
import SquarePeg.NestedSupport
import SquarePeg.RunSupport

/-!
# A chart for comparisons and its compact windows

A nonzero local count at the first stage suffices. The two ends
can subsequently move on *different* connected sets off the
active locus. Every stage uses the full zero set, allowing zero
jump at irrelevant contacts.
-/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

def Free (r : Plane → ℝ) (j : Plane → ℤ) (D : Set Plane) (a b : Plane) : Prop :=
  ∃ S ⊆ D, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧ ∀ z ∈ S, r z = 0 → j z = 0

structure Window (r : Plane → ℝ) (j : Plane → ℤ) (p q : Plane) where
  D : Set Plane
  compact : IsCompact D
  convex : Convex ℝ D
  left : p ∈ D
  right : q ∈ D
  cont : Continuous r
  charge : ContinuousOn j {z ∈ D | r z = 0}

namespace Window
variable {r : Plane → ℝ} {j : Plane → ℤ} {p q : Plane}
  (w : Window r j p q)

instance compactD : CompactSpace w.D := isCompact_iff_compactSpace.mp w.compact
instance connD : PreconnectedSpace w.D :=
  isPreconnected_iff_preconnectedSpace.mp w.convex.isPreconnected

abbrev Z := Zeros (r ∘ (Subtype.val : w.D → Plane))

instance compactZ : CompactSpace w.Z :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (w.cont.comp (continuous_subtype_val (p := fun z => z ∈ w.D)))
      continuous_const).isCompact

def position (z : w.Z) := z.val.val

theorem continuous_position : Continuous w.position :=
  continuous_subtype_val.comp continuous_subtype_val

def test : LocalDegree.Test (r ∘ (Subtype.val : w.D → Plane)) where
  cont := w.cont.comp continuous_subtype_val
  lifts := convex_liftable w.convex ⟨p,w.left⟩
  j z := j (w.position z)
  cj := w.charge.comp_continuous w.continuous_position
    (fun z => ⟨z.val.property,z.property⟩)
  p := ⟨p,w.left⟩
  q := ⟨q,w.right⟩

theorem move {a b : w.D} (h : Free r j w.D a.val b.val) : w.test.free a b := by
  obtain ⟨S,sub,c,hp,hq,off⟩ := h
  let f : S → w.D := fun z => ⟨z.val,sub z.property⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp c
  refine ⟨range f,isPreconnected_range cf,⟨⟨a,hp⟩,rfl⟩,⟨⟨b,hq⟩,rfl⟩,?_⟩
  rintro ⟨_,e⟩ ⟨z,rfl⟩
  exact off z z.property e

/-- The component of a supported point meets every rerouting on any
open subdomain containing the rerouting. -/
theorem supported {x : w.Z} (h : x ∈ w.test.weight.support)
    {a b : Plane} (l : Free r j w.D p a) (k : Free r j w.D q b)
    {U : Set Plane} (u : U ⊆ w.D) :
    Supported (connectedComponent x) U (w.position '' connectedComponent x) a b r := by
  intro α c e d m
  let f : unitInterval → w.D := fun y => ⟨α y,u (m y)⟩
  have cf : Continuous f := c.subtype_mk _
  have fp : w.test.free w.test.p (f 0) := w.move (by change Free r j w.D p (α 0); rwa [e])
  have fq : w.test.free w.test.q (f 1) := w.move (by change Free r j w.D q (α 1); rwa [d])
  let g : Zeros (r ∘ α) → w.Z := fun y => ⟨f y,y.property⟩
  refine ⟨g,(cf.comp continuous_subtype_val).subtype_mk _,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨z,hz,eq⟩
      have e' : r (α y) = 0 := eq ▸ (show r (w.position z) = 0 from z.property)
      have e'' : g ⟨y,e'⟩ = z := Subtype.ext (Subtype.ext eq.symm)
      exact ⟨⟨y,e'⟩,show g ⟨y,e'⟩ ∈ connectedComponent x by rwa [e''],rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨g z,hz,rfl⟩
  intro W hw sw
  exact w.test.along h cf fp fq hw (sw mem_connectedComponent)

end Window
end SquarePeg.Run
