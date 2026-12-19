import SquarePeg.RunAncestry

/-! A supported connected union in the short strip, attached to
the original receiving set at a limit on any fixed comparison. -/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

variable {r : Plane → ℝ} {j : Plane → ℤ} {p q : Plane} {T K S : Set Plane}

structure Branch (r : Plane → ℝ) (j : Plane → ℤ) (p q : Plane) (T L : Set Plane) :
    Prop where
  chain : Exhausted L
  sub : ∀ z ∈ L, z ∈ T ∧ r z = 0 ∧ j z ≠ 0
  cap : Captures r j p q T L

theorem Captures.branch (a : Captures r j p q T K)
    (ot : IsOpen T) (ct : Convex ℝ T) (hr : Continuous r)
    (hj : ContinuousOn j {z ∈ T | r z = 0}) (s : S ⊆ T)
    (c : IsCompact S) (l : IsPreconnected S) (m : p ∈ S) (n : q ∈ S) :
    ∃ L, Branch r j p q T L ∧ (L ∩ (closure K ∩ S)).Nonempty := by
  obtain ⟨V,t,g,w⟩ := windows ot ct (s m) (s n) hr hj
  obtain ⟨b,hb⟩ := w S s c
  let U := fun i => V (b+i)
  have mono : Monotone (fun i => (V i).D) := monotone_nat_of_le_succ g
  have grow (i) : (U i).D ⊆ (U (i+1)).D := g _
  have take (i) : (U i).receives K := by
    obtain ⟨W,_,u,h⟩ := a _ (t (b+i)) (U i).compact
    exact (U i).inherits W (u.trans interior_subset) h
  obtain ⟨z,zs,f⟩ := Window.through U grow c l m n (hb.trans interior_subset) take
  choose x hx e using f
  let M := fun i => (U i).position '' connectedComponent (x i)
  have u (i) : (U i).carries (M i) := ⟨_,hx i,rfl⟩
  have cm (i) := (U i).facts (u i)
  have inc : Monotone M := by
    apply monotone_nat_of_le_succ
    intro i
    have h : (U i).inc (U (i+1)) (grow i) (x i) = x (i+1) :=
      Subtype.ext (Subtype.ext ((e i).trans (e (i+1)).symm))
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨(U i).inc _ (grow i) y,h ▸
      ((U i).inc_cont _ (grow i)).mapsTo_connectedComponent (x i) hy,rfl⟩
  have keep (i) : z ∈ M i := ⟨x i,mem_connectedComponent,e i⟩
  have z₀ : z ∈ ⋃ i, M i := mem_iUnion.mpr ⟨0,keep 0⟩
  have conn : IsConnected (⋃ i, M i) :=
    ⟨⟨z,z₀⟩,isPreconnected_iUnion ⟨z,mem_iInter.mpr keep⟩ fun i => (cm i).2.1.2⟩
  refine ⟨_,⟨⟨conn,M,inc,fun i => ⟨(cm i).1,(cm i).2.1⟩,rfl⟩,?_,?_⟩,z,z₀,zs⟩
  · intro y h
    obtain ⟨i,v⟩ := mem_iUnion.mp h
    obtain ⟨b',r',j'⟩ := (cm i).2.2 y v
    exact ⟨t _ b',r',j'⟩
  intro A sa ca
  obtain ⟨i,d⟩ := w A sa ca
  exact ⟨U i,t _,d.trans (interior_mono (mono (Nat.le_add_left i b))),
    M i,subset_iUnion M i,u i⟩

theorem attach {L : Set Plane} (a : IsConnected K) (b : IsConnected L)
    (m : (L ∩ closure K).Nonempty) : IsConnected (K ∪ L) := by
  obtain ⟨z,l,k⟩ := m
  have c : IsConnected (insert z K) :=
    a.subset_closure (subset_insert _ _) (insert_subset k subset_closure)
  have e : insert z K ∪ L = K ∪ L := by rw [insert_union,insert_eq_of_mem (.inr l)]
  rw [← e]
  exact ⟨c.nonempty.mono subset_union_left,c.2.union z (mem_insert _ _) l b.2⟩

end SquarePeg.Run
