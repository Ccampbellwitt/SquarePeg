import SquarePeg.TransportOrder
import SquarePeg.TransportRetreat

/-! At one calibrated unit encounter, ordered acute pairs or a connected return barrier. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {d z : ℝ}

open Exchange

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

def Through (a : Sectors γ) (b r c s d z : ℝ) :=
  ∃ l u, z ∈ Ioo l u ∧ Icc l u ⊆ Ioo d (d+1) ∧
    ∃ K L S, Covers Test.F a (d,b) (d,r) l u K ∧
      Covers Test.E a (c,d+1) (s,d+1) l u L ∧
      Matched a K L l u S ∧ Ordered γ S

theorem join_at (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ)) {c r : ℝ}
    (e : joint a b r c s d z) : Through a b r c s d z := by
  obtain ⟨l,u,m,i,K,L,g,f⟩ := e
  obtain ⟨S,p⟩ := select h g f (m.1.trans m.2)
  exact ⟨l,u,m,i,K,L,S,g,f,p,p.separated h miss g.1.actual f.1.actual⟩

theorem UnitPair.transport (u : UnitPair A k b s d T)
    (miss : ¬ HasCenteredSquare (range A.γ)) :
    (∃ z ∈ ({A.r,A.c} : Set ℝ), Through k b A.r A.c s d z) ∨ Separates A b s := by
  rcases u.alternative miss with ⟨q,m,g⟩|w
  · exact .inl ⟨q,m,join_at u.calibrated miss g⟩
  exact .inr w

theorem UnitPair.through (u : UnitPair A k b s d T)
    (miss : ¬ HasCenteredSquare (range A.γ))
    {U : Set ℂ} (c : IsPreconnected U) (m : Complex.I ∈ U) (n : 0 ∈ U)
    (g : Disjoint U (barrier A b s d)) :
    ∃ z ∈ ({A.r,A.c} : Set ℝ), Through k b A.r A.c s d z := by
  obtain ⟨q,t,w⟩ := u.join miss c m n g
  exact ⟨q,t,join_at u.calibrated miss w⟩

end SquarePeg.Transport
