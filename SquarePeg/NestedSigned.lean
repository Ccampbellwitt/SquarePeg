import SquarePeg.NestedWall

/-! Central nesting with the same common half for every active reading. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

def Quartet (a : Sectors γ) (b r c s d e z : ℝ) :=
  ∃ l v K L, Families a b r c s d e z l v K L ∧ Opposite a K L ∧
    (z ∈ Icc r c → Directed a K L) ∧ LegRange Test.F K d b r ∧ LegRange Test.E L d c s ∧
    (All a Test.F Test.E e K L ∨ All a Test.E Test.F e L K)

theorem quartet (u : UnitPair A k b s d T) (miss : ¬ HasCenteredSquare (range A.γ))
    (w : Only T b A.r A.c s d) (n : NoExtra A b s) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ z, Qualifies A k b s d z → Quartet k b A.r A.c s d e z := by
  obtain ⟨e,i,v⟩ := families u miss w
  refine ⟨e,i,fun z q => ?_⟩
  obtain ⟨l,t,K,L,f⟩ := v z q
  obtain ⟨x,y⟩ := f.wall u.br u.cs u.parents u.left u.right u.calibrated
  exact ⟨l,t,K,L,f,u.children n f.first f.second,f.directed u.br u.cs,x,y,
    f.four u.parents u.left u.right u.calibrated miss⟩

theorem alternative (u : UnitPair A k b s d T) (miss : ¬ HasCenteredSquare (range A.γ))
    (w : Only T b A.r A.c s d) (n : NoExtra A b s) :
    (∃ e, ∃ z ∈ ({A.r,A.c} : Set ℝ), Quartet k b A.r A.c s d e z) ∨ Separates A b s := by
  rcases dichotomy u with ⟨z,v,t⟩|t
  · obtain ⟨e,_,h⟩ := quartet u miss w n
    exact .inl ⟨e,z,v,h z t⟩
  exact .inr t

end SquarePeg.Nested
