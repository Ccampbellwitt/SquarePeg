import SquarePeg.NestedRays

/-! Lifting every ray hit back to the unique outer configuration. -/
noncomputable section
namespace SquarePeg.Nested
open Set
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {g : X → ℂ} {f : Y → ℂ}

structure Shields (g : X → ℂ) (f : Y → ℂ) : Prop where
  inner : Continuous g
  outer : Continuous f
  injective : Function.Injective f
  gx : ∀ x, 0 ≤ (g x).re
  fy : ∀ y, 0 ≤ (f y).re
  clear : ∀ x, g x ∉ range f
  wall : ∃ x, Wall (range f) (g x)

theorem Shields.pull (s : Shields g f) {Z : Type*} [MetricSpace Z]
    (p : Z → X) (c : Continuous p) (u : Function.Surjective p) :
    Shields (g ∘ p) f := by
  obtain ⟨x,a⟩ := s.wall
  obtain ⟨z,rfl⟩ := u x
  exact ⟨s.inner.comp c,s.outer,s.injective,fun t => s.gx _,s.fy,
    fun t => s.clear _,z,a⟩

def Beyond (p q w : ℂ) := ∃ t : ℝ, 0 < t ∧ q = p + t * w

structure Projects (S : Set (X × Y)) : Prop where
  compact : IsCompact S
  connected : IsConnected S
  onto : ∀ x, ∃ y, (x,y) ∈ S

variable [CompactSpace X] [ConnectedSpace X] [CompactSpace Y] [ConnectedSpace Y]

theorem Shields.ray_hits (s : Shields g f) {w : X → ℂ} (t : Continuous w)
    (d : ∀ x, 0 ≤ (w x).re) (n : ∀ x, w x ≠ 0) :
    ∃ S : Set (X × Y), Projects S ∧ ∀ p ∈ S, Beyond (g p.1) (f p.2) (w p.1) := by
  obtain ⟨a,m⟩ := s.wall
  have r : ∀ x ∈ range f, 0 ≤ x.re := by rintro _ ⟨x,rfl⟩; exact s.fy _
  obtain ⟨b,p,A,k,c,i,v⟩ := rays (isCompact_range s.outer) (isConnected_range s.outer)
    r s.inner s.gx s.clear m t d n
  choose F e using (fun x : A => (i _ x.property).1)
  have u : Continuous F := by
    apply (s.outer.isClosedEmbedding s.injective).isEmbedding.isInducing.continuous_iff.mpr
    have j : f ∘ F = ray g w b ∘ Subtype.val := funext e
    rw [j]
    exact (ray_cont s.inner t b).comp continuous_subtype_val
  let B := fun x : A => (x.val.1,F x)
  have h : Continuous B := (continuous_fst.comp continuous_subtype_val).prodMk u
  letI : CompactSpace A := isCompact_iff_compactSpace.mp k
  letI : ConnectedSpace A := isConnected_iff_connectedSpace.mp c
  refine ⟨range B,⟨isCompact_range h,isConnected_range h,?_⟩,?_⟩
  · intro x
    obtain ⟨t,j⟩ := v x
    exact ⟨_,⟨(x,t),j⟩,rfl⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨(x.val.2:ℝ)*b,mul_pos (i _ x.property).2 p,e x⟩

end SquarePeg.Nested
