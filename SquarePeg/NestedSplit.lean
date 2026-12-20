import SquarePeg.TransportParents

/-! A closed cover with at most two common points has a preconnected side. -/
noncomputable section
namespace SquarePeg.Nested
open Set
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {S U V : Set X} {p q : X}

def Cut (S U : Set X) (p q : X) :=
  ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A ⊆ U ∧ B ⊆ U ∧
    S ∩ U ⊆ A ∪ B ∧ p ∈ A ∧ q ∈ B ∧ ∀ x ∈ S, x ∈ A → x ∉ B

theorem orient (c : IsPreconnected S) (k : IsClosed U) (l : IsClosed V)
    (cover : S ⊆ U ∪ V) (wall : ∀ x ∈ S, x ∈ U → x ∈ V → x = p ∨ x = q)
    (a : p ∈ S ∩ U) (b : q ∈ S ∩ U) (bad : ¬ IsPreconnected (S ∩ U)) :
    Cut S U p q := by
  rw [isPreconnected_closed_iff] at bad
  push_neg at bad
  obtain ⟨A,B,h,j,i,⟨x,t,g⟩,⟨y,v,w⟩,e⟩ := bad
  have pair (r : X) (m : r ∈ S ∩ U) : r ∈ A ∨ r ∈ B := i m
  have only (z) (s : z ∈ S ∩ U) (u : z ∈ A) (f : z ∈ B) : False :=
    (show (S ∩ U ∩ (A ∩ B)).Nonempty from ⟨z,s,u,f⟩).ne_empty e
  have diff {L R : Set X} (o : IsClosed L) (d : IsClosed R)
      (both : S ∩ U ⊆ L ∪ R) (no : ∀ z ∈ S ∩ U, z ∈ L → z ∉ R)
      {r : X} (rr : r ∈ S ∩ U) (m : r ∈ R) (u : p ∈ L) (f : q ∈ L) : False := by
    have sub : S ⊆ (V ∪ L) ∪ (U ∩ R) := by
      intro z s
      rcases cover s with t|t
      · rcases both ⟨s,t⟩ with g|g
        · exact .inl (.inr g)
        exact .inr ⟨t,g⟩
      exact .inl (.inl t)
    obtain ⟨z,s,t,w,g⟩ := isPreconnected_closed_iff.mp c _ _ (l.union o) (k.inter d)
      sub ⟨p,a.1,.inr u⟩ ⟨r,rr.1,rr.2,m⟩
    apply no z ⟨s,w⟩ _ g
    rcases t with v|v
    · rcases wall z s w v with rfl|rfl <;> assumption
    exact v
  have inc : S ∩ U ⊆ U ∩ A ∪ U ∩ B := by
    intro z s
    exact (i s).imp (fun u => ⟨s.2,u⟩) (fun u => ⟨s.2,u⟩)
  rcases pair p a with u|u <;> rcases pair q b with f|f
  · exact (diff h j i only v w u f).elim
  · exact ⟨_,_,k.inter h,k.inter j,inter_subset_left,inter_subset_left,inc,
      ⟨a.2,u⟩,⟨b.2,f⟩,fun z s l r => only z ⟨s,l.1⟩ l.2 r.2⟩
  · exact ⟨_,_,k.inter j,k.inter h,inter_subset_left,inter_subset_left,union_comm _ _ ▸ inc,
      ⟨a.2,u⟩,⟨b.2,f⟩,fun z s l r => only z ⟨s,l.1⟩ r.2 l.2⟩
  exact (diff j h (fun _ s => (i s).symm) (fun z s a b => only z s b a) t g u f).elim

end SquarePeg.Nested
