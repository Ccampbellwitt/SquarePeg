import SquarePeg.NestedStrict

/-! A connected quartet of ordered, opposite-sign triangles or a connected barrier of short returns. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {K L : Set Plane} {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s l v : ℝ}

theorem classify (u : UnitPair A k b s d T) (miss : ¬ HasCenteredSquare (range A.γ))
    (f : Families k b A.r A.c s d e z l v K L) (m : z ∈ Icc A.r A.c) :
    Outcome k K L d e := by
  have h := u.calibrated
  have ne : e ≠ 0 := by rcases f.sign with rfl|rfl <;> norm_num
  obtain ⟨a,t⟩ := u.parents.both h u.left u.right
  obtain ⟨i,j⟩ := f.wall u.br u.cs u.parents u.left u.right h
  rcases f.position u.parents u.left u.right h miss with w|w
  · refine .inl ⟨all_matches f.first.1 f.second.1 w ne,
      strict_or_mid h (.inl ⟨rfl,rfl⟩) ne f.first.1 f.second.1 w ?_⟩
    obtain ⟨x,_,p,o⟩ := f.first.2.1
    refine ⟨_,p,a.constant x,fun q y r => ?_⟩
    simpa [Earlier] using o.trans ((f.central.1.trans_le m.2).trans (j q y r).1)
  refine .inr ⟨all_matches f.second.1 f.first.1 w ne,
    strict_or_mid h (.inr ⟨rfl,rfl⟩) ne f.second.1 f.first.1 w ?_⟩
  obtain ⟨x,_,p,o⟩ := f.second.2.2.1
  refine ⟨_,p,t.constant x,fun q y r => ?_⟩
  simpa [Earlier] using (i q y r).2.trans (m.1.trans_lt (f.central.2.trans o))

theorem ordered (u : UnitPair A k b s d T) (miss : ¬ HasCenteredSquare (range A.γ))
    (w : Only T b A.r A.c s d) (n : NoExtra A b s) :
    (∃ e, ∃ z ∈ ({A.r,A.c} : Set ℝ), ∃ l v K L,
      Families k b A.r A.c s d e z l v K L ∧ Opposite k K L ∧
        Directed k K L ∧ Outcome k K L d e) ∨ Separates A b s := by
  rcases alternative u miss w n with ⟨e,z,m,l,v,K,L,f,b,t,_⟩|g
  · have y : z ∈ Icc A.r A.c := by
      simp only [mem_insert_iff,mem_singleton_iff] at m
      rcases m with rfl|rfl <;> simp [u.axes.2.1.le]
    exact .inl ⟨e,z,m,l,v,K,L,f,b,t y,classify u miss f y⟩
  exact .inr g

end SquarePeg.Nested
