import SquarePeg.TransportCompanions

/-! A connected matching of acute marks between children of opposite strict signs. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

open Exchange

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

def Signed (a : Sectors γ) (b r c s d z : ℝ) :=
  ∃ l u, z ∈ Ioo l u ∧ Icc l u ⊆ Ioo d (d+1) ∧
    ∃ K L S, Covers Test.F a (d,b) (d,r) l u K ∧
      Covers Test.E a (c,d+1) (s,d+1) l u L ∧
      Matched a K L l u S ∧ Ordered γ S ∧ Opposite a K L

theorem UnitPair.strengthen (u : UnitPair A k b s d T) (f : NoExtra A b s)
    (e : Through k b A.r A.c s d z) : Signed k b A.r A.c s d z := by
  obtain ⟨l,v,m,i,K,L,S,p,q,t,o⟩ := e
  exact ⟨l,v,m,i,K,L,S,p,q,t,o,u.children f p q⟩

theorem UnitPair.signed_transport (u : UnitPair A k b s d T)
    (miss : ¬ HasCenteredSquare (range A.γ)) (f : NoExtra A b s) :
    (∃ z ∈ ({A.r,A.c} : Set ℝ), Signed k b A.r A.c s d z) ∨ Separates A b s := by
  rcases u.transport miss with ⟨z,m,e⟩|g
  · exact .inl ⟨z,m,u.strengthen f e⟩
  exact .inr g

theorem UnitPair.signed_through (u : UnitPair A k b s d T)
    (miss : ¬ HasCenteredSquare (range A.γ)) (f : NoExtra A b s)
    {U : Set ℂ} (c : IsPreconnected U) (m : Complex.I ∈ U) (n : 0 ∈ U)
    (g : Disjoint U (barrier A b s d)) :
    ∃ z ∈ ({A.r,A.c} : Set ℝ), Signed k b A.r A.c s d z := by
  obtain ⟨q,t,w⟩ := u.through miss c m n g
  exact ⟨q,t,u.strengthen f w⟩

end SquarePeg.Transport
