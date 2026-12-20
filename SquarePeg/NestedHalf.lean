import SquarePeg.NestedSplit

/-! Pasting the two incompatible separators and selecting one connected half. -/
noncomputable section
namespace SquarePeg.Nested
open Set
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {S U V : Set X} {p q : X}

theorem choose (c : IsPreconnected S) (k : IsClosed U) (l : IsClosed V)
    (cover : S ⊆ U ∪ V) (wall : ∀ x ∈ S, x ∈ U → x ∈ V → x = p ∨ x = q)
    (a : p ∈ S ∩ (U ∩ V)) (b : q ∈ S ∩ (U ∩ V)) :
    IsPreconnected (S ∩ U) ∨ IsPreconnected (S ∩ V) := by
  by_contra! bad
  obtain ⟨A,B,o,v,i,j,m,r,s,f⟩ := orient c k l cover wall
    ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩ bad.1
  obtain ⟨C,D,u,w,d,e,n,y,z,g⟩ := orient c l k (fun _ h => (cover h).symm)
    (fun x t p q => wall x t q p) ⟨a.1,a.2.2⟩ ⟨b.1,b.2.2⟩ bad.2
  have sub : S ⊆ (A ∪ C) ∪ (B ∪ D) := by
    intro x h
    rcases cover h with t|t
    · exact (m ⟨h,t⟩).imp Or.inl Or.inl
    exact (n ⟨h,t⟩).imp Or.inr Or.inr
  obtain ⟨x,t,h,b⟩ := isPreconnected_closed_iff.mp c _ _ (o.union u) (v.union w)
    sub ⟨p,a.1,.inl r⟩ ⟨q,b.1,.inl s⟩
  rcases h with h|h <;> rcases b with b|b
  · exact f x t h b
  · rcases wall x t (i h) (e b) with rfl|rfl
    · exact g _ t y b
    exact f _ t h s
  · rcases wall x t (j b) (d h) with rfl|rfl
    · exact f _ t r b
    exact g _ t h z
  exact g x t h b

def half (f : X → ℝ) (d e : ℝ) : Set X := {x | 0 ≤ e * (f x - d)}

theorem half_connected {f : X → ℝ} {d : ℝ} (c : IsPreconnected S) (t : Continuous f)
    (wall : ∀ x ∈ S, f x = d → x = p ∨ x = q)
    (a : p ∈ S) (b : q ∈ S) (u : f p = d) (v : f q = d) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ IsPreconnected (S ∩ half f d e) := by
  rcases choose (U := {x | d ≤ f x}) (V := {x | f x ≤ d}) c
    (isClosed_le continuous_const t) (isClosed_le t continuous_const)
    (fun x _ => le_total d (f x)) (fun x h r s => wall _ h (le_antisymm s r))
    ⟨a,u.ge,u.le⟩ ⟨b,v.ge,v.le⟩ with h|h
  · exact ⟨1,.inl rfl,by simpa [half] using h⟩
  exact ⟨-1,.inr rfl,by simpa [half] using h⟩

end SquarePeg.Nested
