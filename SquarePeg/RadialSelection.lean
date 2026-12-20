import SquarePeg.RadialArms

/-! Joint geometric selection implies the order constraints needed
for the signed radial degree. All marks belong to the same parent. -/
noncomputable section
namespace SquarePeg.RadialWord
open Axial FreeGroup Zone

variable {T : Type*} [TopologicalSpace T]
  {γ : ℝ → ℂ} {s : Cut γ T} {u v w : Reading} {x y : Zone}

theorem Joint.one (q : Joint s u) (e : Has x u) : ∃ m, On s m ∧ m.zone = x := by
  obtain ⟨l,rfl',r,_⟩ := q
  unfold Has at e
  rw [rfl'] at e
  obtain ⟨m,h,g⟩ := List.mem_map.mp e
  exact ⟨m,r m h,g⟩

theorem Joint.two (q : Joint s u) (e : [x,y].Sublist (u.map Prod.fst)) :
    ∃ m n, On s m ∧ On s n ∧ Before m n ∧ m.zone = x ∧ n.zone = y := by
  obtain ⟨l,eq,r,f⟩ := q
  rw [eq] at e
  obtain ⟨l',sub,h⟩ := List.sublist_map_iff.mp e
  obtain ⟨m,j,rfl,hx,g⟩ := List.map_eq_cons_iff.mp h.symm
  obtain ⟨n,k,rfl,hy,_⟩ := List.map_eq_cons_iff.mp g
  have p := f.sublist sub
  rw [List.pairwise_cons] at p
  exact ⟨m,n,r m (sub.subset (by simp)),r n (sub.subset (by simp)),
    p.1 n (by simp),hx,hy⟩

variable [PreconnectedSpace T]

theorem Joint.order (q : Joint s u) (h : Has A u) (k : Has Zone.T u) : Order u := by
  obtain ⟨a₀,qa,ha⟩ := q.one h
  obtain ⟨t₀,qt,ht⟩ := q.one k
  have short (x y : Zone) (nx : x ≠ a) (nt : x ≠ t) (sm : Small y) : Avoid x y u := by
    intro e
    obtain ⟨m,n,p,r,l,mx,ny⟩ := q.two e
    have b (o) := (l o).trans (r.low (ny.symm ▸ sm) o)
    have f : x = A ∨ x = Zone.T ∨ x = U ∨ x = V := by cases x <;> simp_all
    rcases f with g|g|g|g
    · exact not_lt_of_ge (b (s.seq 0)).le (p.high (.inl (mx.trans g)) (s.seq 0))
    · exact not_lt_of_ge (b (s.seq 0)).le (p.high (.inr (mx.trans g)) (s.seq 0))
    · exact p.no_left qa (fun o => (b o).trans (qa.high (.inl ha) o)) (mx.trans g) ha
    exact p.no_right qt (fun o => (b o).trans (qt.high (.inr ht) o)) (mx.trans g) ht
  refine ⟨fun x i j => ⟨short _ _ i j (.inl rfl),short _ _ i j (.inr rfl)⟩,?_,?_⟩
  · intro d
    obtain ⟨_,_,p,r,l,mx,ny⟩ := q.two d
    exact p.no_left r l mx ny
  intro d
  obtain ⟨_,_,p,r,l,mx,ny⟩ := q.two d
  exact p.no_right r l mx ny

/-- The mark before X is nearer to P than the one after X.
Both are on the far half and have the indicated common angular level. -/
def Straddles (s : Cut γ T) :=
  ∃ m n, On s m ∧ On s n ∧ m.zone = A ∧ n.zone = Zone.T ∧
    ∀ o, s.g.start o < m.pos o ∧ m.pos o < s.x o ∧
      s.x o < n.pos o ∧ n.pos o < s.g.stop o ∧
      1/2 < m.r o ∧ m.r o < n.r o ∧ n.r o < 1 ∧
      s.g.θ o (m.pos o) = s.g.α o + (s.j : ℝ) ∧
      s.g.θ o (n.pos o) = s.g.α o + (s.j : ℝ)

theorem Joint.straddles (q : Joint s u) (f : Fresh u) (h : Alt true u)
    (pa : ordered u [a] = 0) (pt : ordered u [t] = 0)
    (qA : ordered u [A] = 1) (qT : ordered u [Zone.T] = -1) :
    ordered u [A,Zone.T] = -1 ∧ Straddles s := by
  have o := q.order (has (by omega)) (has (by omega))
  have r := interlace h f o pa pt qA qT
  obtain ⟨m,n,p,v,lt,g,j⟩ := q.two
    (x := A) (y := Zone.T) (ordered_sublist (by omega))
  have l := p.early (.inr g)
  have b := v.late (.inr j)
  exact ⟨r,m,n,p,v,g,j,fun i => ⟨(l i).1,(l i).2,(b i).1,(b i).2,
    p.high (.inl g) i,lt i,(v.rad i).2,p.level (.inl g) i,v.level (.inr j) i⟩⟩

/-- The order and the signed radial pair count on the original reading
come from a joint realization of its reduced prefix only. -/
theorem joint_test (h : Alt true w) (e : reduce w = u ++ v)
    (outer : ∀ x ∈ v.map Prod.fst, x = U ∨ x = V)
    (q : Joint s u) (pa : ordered w [a] = 0) (pt : ordered w [t] = 0)
    (qA : ordered w [A] = 1) (qT : ordered w [Zone.T] = -1) :
    ordered w [A,Zone.T] = -1 ∧ Straddles s := by
  have f := h.fresh
  have g := h.red (reduce.red (L := w))
  rw [e] at f g
  have cut {x} (nu : x ≠ U) (nv : x ≠ V) : ordered w [x] = ordered u [x] :=
    reduced_trim e [] (by simp) (fun m => (outer x m).elim nu nv)
  rw [cut (by decide) (by decide)] at pa pt qA qT
  have r := q.straddles f.take g.take pa pt qA qT
  have c : ¬ Has Zone.T v := fun m => by simpa using outer _ m
  exact ⟨(reduced_trim e [A] (by simp) c).trans r.1,r.2⟩

end SquarePeg.RadialWord
