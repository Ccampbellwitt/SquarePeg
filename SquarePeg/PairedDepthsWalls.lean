import SquarePeg.PairedDepthsLatticeRank
import Mathlib.Tactic.FinCases

/-! # Counts at rectangular faces

An outward derivative excludes all cells with a transverse edge. The
total on a plane grid is computed using an auxiliary linear ordering.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

variable {n : ℕ} {i : Axis} {b d : ℤ} {r : Node → ℕ} {v : Node}

/-- At an outward face every cell owned by this vertex is flat. -/
theorem count_wall (hv : v ∈ wall n i b) (dz : d = 1 ∨ d = -1)
    (out : move v i d ∉ box n) (back : Backward (box n) r v i d) :
    count (box n) r v = count (wall n i b) r v := by
  apply count_on (wall_sub n i b)
  intro p hp w hw
  obtain ⟨a,c,m⟩ := mem_owned.mp hp
  have keep := mem_cellsOn.mp a
  have e := (mem_wall.mp hv).2
  refine mem_wall.mpr ⟨keep w hw,?_⟩
  by_contra f
  have vary : i ∈ p.2 := by
    by_contra h
    exact f ((fixed_coordinate hw h).trans ((fixed_coordinate c h).symm.trans e))
  let t := flat p i d
  have h : i ∉ t.2 := notMem_erase _ _
  have corners (u : Node) : Corner p u ↔ Corner t u ∨ ∃ z, Corner t z ∧ u = move z i d := by
    have ee := prism_corner (v := u) h dz
    rw [show prism t i d = p from prism_flat _ _ _ vary] at ee
    exact ee
  rcases (corners v).mp c with l|⟨z,l,j⟩
  · exact out (keep _ ((corners _).mpr (Or.inr ⟨v,l,rfl⟩)))
  have b' : Corner p (move v i (-d)) := by
    rw [j,move_move]
    exact (corners _).mpr (Or.inl l)
  exact (back (keep _ b')).not_le (m _ b')

private theorem top_count {X : Finset Node} (hv : v ∈ X)
    (h : ∀ w ∈ X, r v ≤ r w → w = v) : count X r v = 1 := by
  have eq : owned X r v = {(v,∅)} := by
    ext p
    rw [mem_singleton,mem_owned]
    constructor
    · rintro ⟨q,c,m⟩
      have uniq (w) (hw : Corner p w) := h w (mem_cellsOn.mp q _ hw) (m _ hw)
      refine Prod.ext (uniq _ (lower_corner p)) ?_
      apply eq_empty_of_forall_notMem
      intro j hj
      have hw : Corner p (move p.1 j 1) := by
        intro k
        by_cases e : k = j
        · subst k; exact Or.inr ⟨hj,move_eq _ _ _⟩
        exact Or.inl (move_ne _ _ e)
      have he := congrFun ((uniq _ hw).trans (uniq _ (lower_corner p)).symm) j
      simp at he
    rintro rfl
    have unique (w) (hw : Corner (v,∅) w) : w = v := by
      funext j
      exact fixed_coordinate hw (by simp)
    refine ⟨mem_cellsOn.mpr ?_,lower_corner _,?_⟩
    · intro w hw
      rwa [unique w hw]
    intro w hw
    rw [unique w hw]
  simp [count,eq,weight]


private def height (v : Node) : ℤ := v 0 + v 1 + v 2

private theorem height_step (v : Node) (i : Axis) (d : ℤ) :
    height (move v i d) = height v + d := by
  fin_cases i <;> simp [height,move] <;> ring

/-- A nonempty coordinate plane in the box has Euler characteristic one. -/
theorem euler_wall (n : ℕ) (i : Axis) {b : ℤ} (lo : 0 ≤ b) (hi : b ≤ n) :
    euler (wall n i b) = 1 := by
  let t : Node := fun k => if k = i then b else n
  have ht : t ∈ wall n i b := by
    refine mem_wall.mpr ⟨mem_box.mpr ?_,by simp [t]⟩
    intro k
    unfold t
    split <;> omega
  obtain ⟨r,inj,ord⟩ := exists_rank (wall n i b) height
  have small (v) (hv : v ∈ wall n i b) (j) : v j ≤ t j := by
    obtain ⟨a,e⟩ := mem_wall.mp hv
    by_cases f : j = i
    · simp [t,f,e]
    simpa [t,f] using (mem_box.mp a j).2
  have eq (v) (hv : v ∈ wall n i b) (e : height t ≤ height v) : v = t := by
    have a := small v hv 0
    have c := small v hv 1
    have d := small v hv 2
    unfold height at e
    funext j
    fin_cases j <;> simp <;> omega
  rw [← sum_count _ _ inj, sum_eq_single_of_mem t ht]
  · apply top_count ht
    intro v hv he
    exact eq v hv (le_of_not_gt (fun h => (ord v hv t ht h).not_le he))
  intro v hv ne
  obtain ⟨j,hj⟩ : ∃ j, v j < t j := by
    by_contra! h
    exact ne (funext fun j => le_antisymm (small v hv j) (h j))
  have ji : i ≠ j := by
    intro e
    subst j
    simp [t,(mem_wall.mp hv).2] at hj
  have lt : v j < n := by simpa [t,Ne.symm ji] using hj
  apply cancel_count (i := j) (d := 1) (Or.inl rfl)
  · intro w hw _ same
    obtain ⟨a,e⟩ := mem_wall.mp hw
    have l := (mem_box.mp a j).1
    have hh : move w j 1 ∈ wall n i b :=
      mem_wall.mpr ⟨move_mem_box a (by omega) (by omega),(move_ne _ _ ji).trans e⟩
    exact ⟨hh,ord w hw _ hh (by rw [height_step]; omega)⟩
  intro h
  apply ord _ h _ hv
  rw [height_step]
  omega

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
