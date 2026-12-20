import SquarePeg.EncounterLabel
import SquarePeg.ArcSeparation

/-!
# A compact crossing or escape at the exact target

No properness of the relative scale coordinate is assumed. Only
the physical size must have compact positive superlevel sets.
-/
namespace SquarePeg.Encounter
open Set

variable {X : Type*} [MetricSpace X] {L R : X → Prop}

theorem Links.component [CompactSpace X] (d : Links L R)
    (l : IsClosed {x | L x}) (r : IsClosed {x | R x}) :
    ∃ x y : X, L x ∧ R y ∧ y ∈ connectedComponent x := by
  by_contra! h
  have e : ∀ x ∈ {x | L x}, Disjoint (connectedComponent x) {x | R x} :=
    fun x m => disjoint_left.mpr fun y k n => h x y m n k
  obtain ⟨V,v,a,b⟩ := (OuterArc.clopen_separation_iff l r).mpr e
  exact d V Vᶜ v.isClosed v.isOpen.isClosed_compl disjoint_compl_right
    (fun _ => by rw [union_compl_self]; trivial) (fun _ k => a k)
    (fun _ m k => disjoint_left.mp b k m)

variable {f g : X → ℝ} {c t ε : ℝ}

/-- Paste by the sign at t on the entire discarded region. Only the
cut g=c needs the wider angular or scale gap. -/
theorem Links.core (d : Links L R) (cf : Continuous f) (cg : Continuous g)
    (p : 0 < ε) (lo : ∀ x, L x → f x ≤ t-ε) (hi : ∀ x, R x → t+ε ≤ f x)
    (avoid : ∀ x, g x ≤ c → f x ≠ t)
    (gap : ∀ x, g x = c → f x ≤ t-ε ∨ t+ε ≤ f x) :
    Links (fun x : {x | c ≤ g x} => f x ≤ t-ε)
      (fun x : {x | c ≤ g x} => t+ε ≤ f x) := by
  intro A B a b sep cov left right
  let U := {x | g x ≤ c ∧ f x ≤ t} ∪ Subtype.val '' A
  let V := {x | g x ≤ c ∧ t ≤ f x} ∪ Subtype.val '' B
  have k : IsClosed {x | c ≤ g x} := isClosed_le continuous_const cg
  have m := isClosed_le cg (continuous_const (y := c))
  have u : IsClosed U := (m.inter (isClosed_le cf continuous_const)).union
    (k.isClosedMap_subtype_val _ a)
  have v : IsClosed V := (m.inter (isClosed_le continuous_const cf)).union
    (k.isClosedMap_subtype_val _ b)
  apply d U V u v
  · apply disjoint_left.mpr
    rintro x (⟨l,h⟩|⟨z,hz,rfl⟩) (⟨j,w⟩|⟨y,hy,e⟩)
    · exact avoid x l (le_antisymm h w)
    · subst x
      exact disjoint_left.mp sep (left y ((gap y (le_antisymm l y.property)).resolve_right
        (by linarith))) hy
    · exact disjoint_left.mp sep hz (right z ((gap z (le_antisymm j z.property)).resolve_left
        (by linarith)))
    · exact disjoint_left.mp sep hz ((Subtype.ext e : y = z) ▸ hy)
  · intro x
    rcases le_total (g x) c with h|h
    · rcases le_total (f x) t with j|j
      · exact .inl (.inl ⟨h,j⟩)
      exact .inr (.inl ⟨h,j⟩)
    rcases cov ⟨x,h⟩ with k|k
    · exact .inl (.inr ⟨⟨x,h⟩,k,rfl⟩)
    exact .inr (.inr ⟨⟨x,h⟩,k,rfl⟩)
  · intro x hx
    rcases le_total (g x) c with h|h
    · exact .inl ⟨h,by linarith [lo x hx]⟩
    exact .inr ⟨⟨x,h⟩,left _ (lo x hx),rfl⟩
  · intro x hx
    rcases le_total (g x) c with h|h
    · exact .inl ⟨h,by linarith [hi x hx]⟩
    exact .inr ⟨⟨x,h⟩,right _ (hi x hx),rfl⟩

end SquarePeg.Encounter
