import SquarePeg.EncounterOrder

/-! Localization at a single discrete label, with no compactness. -/
namespace SquarePeg.Encounter
open Set

variable {X : Type*} [TopologicalSpace X] {L R : X → Prop}

theorem Links.initial (d : Links L R) : ∃ x, L x := by
  by_contra! h
  exact d ∅ univ isClosed_empty isClosed_univ (by simp) (fun _ => .inr trivial)
    (fun x m => (h x m).elim) (fun _ _ => trivial)

theorem Links.final (d : Links L R) : ∃ x, R x := by
  by_contra! h
  exact d univ ∅ isClosed_univ isClosed_empty (by simp) (fun _ => .inl trivial)
    (fun _ _ => trivial) (fun x m => (h x m).elim)

theorem Links.intermediate (d : Links L R) {u : X → ℝ} (hu : Continuous u)
    {t : ℝ} (lo : ∀ x, L x → u x ≤ t) (hi : ∀ x, R x → t ≤ u x) :
    ∃ x, u x = t := by
  by_contra! n
  exact d _ _ (isClosed_le hu continuous_const) (isClosed_le continuous_const hu)
    (disjoint_left.mpr fun x p q => n x (le_antisymm p q))
    (fun x => le_total (u x) t) lo hi

omit [TopologicalSpace X] in
private theorem other {A B : Set X} (dis : Disjoint A B)
    (cov : ∀ x, x ∈ A ∪ B) : Aᶜ = B :=
  Set.ext fun x => ⟨fun h => (cov x).resolve_left h,
    fun h k => disjoint_left.mp dis k h⟩

/-- A coloring with arbitrarily many locally constant values retains
a whole passage in one color. -/
theorem Links.label (d : Links L R) {ι : Type*} (j : X → ι)
    (hj : ∀ i, IsOpen {x | j x = i}) :
    ∃ i, Links (fun x : {x | j x = i} => L x) (fun x : {x | j x = i} => R x) := by
  classical
  by_contra h
  unfold Links at h
  push_neg at h
  choose A B ca cb dis cov lo hi using h
  let U := ⋃ i, Subtype.val '' A i
  let V := ⋃ i, Subtype.val '' B i
  have eq : Uᶜ = V := by
    apply other
    · apply disjoint_left.mpr
      intro x m n
      obtain ⟨i,z,u,rfl⟩ := mem_iUnion.mp m
      obtain ⟨k,y,v,e⟩ := mem_iUnion.mp n
      have same : i = k := z.property.symm.trans ((congrArg j e.symm).trans y.property)
      subst k
      exact disjoint_left.mp (dis i) u ((Subtype.ext e : y = z) ▸ v)
    · intro x
      let y : {z | j z = j x} := ⟨x,rfl⟩
      rcases cov (j x) y with k|k
      · exact .inl (mem_iUnion.mpr ⟨j x,y,k,rfl⟩)
      · exact .inr (mem_iUnion.mpr ⟨j x,y,k,rfl⟩)
  have ou : IsOpen U := isOpen_iUnion fun i => (hj i).isOpenMap_subtype_val _
    (by rw [← compl_compl (A i),other (dis i) (cov i)]; exact (cb i).isOpen_compl)
  have ov : IsOpen V := isOpen_iUnion fun i => (hj i).isOpenMap_subtype_val _
    (by rw [← other (dis i) (cov i)]; exact (ca i).isOpen_compl)
  refine d U V (isOpen_compl_iff.mp (by rwa [eq])) (by rw [← eq]; exact ou.isClosed_compl)
    (by rw [← eq]; exact disjoint_compl_right) (fun x => by rw [← eq,union_compl_self]; trivial)
    (fun x hx => mem_iUnion.mpr ⟨j x,⟨x,rfl⟩,lo _ _ hx,rfl⟩)
    (fun x hx => mem_iUnion.mpr ⟨j x,⟨x,rfl⟩,(hi _).1 _ hx,rfl⟩)

end SquarePeg.Encounter
