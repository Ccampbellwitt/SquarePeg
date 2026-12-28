import SquarePeg.PairedDepthsPrisms

/-!
# Cancellation of the local alternating sum

A strict increase on a parallel family of grid edges pairs all cells
owned by the given vertex. Comparison only to its own neighbors would
not suffice for the prism construction.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

variable {X Y : Finset Node} {r : Node → ℕ} {v : Node} {p : Cell} {i : Axis} {d : ℤ}

def Forward (X : Finset Node) (r : Node → ℕ) (v : Node) (i : Axis) (d : ℤ) :=
  ∀ w ∈ X, Near w v → w i = v i → move w i d ∈ X ∧ r w < r (move w i d)

def Backward (X : Finset Node) (r : Node → ℕ) (v : Node) (i : Axis) (d : ℤ) :=
  move v i (-d) ∈ X → r (move v i (-d)) < r v

theorem own_prism (dz : d = 1 ∨ d = -1) (step : Forward X r v i d)
    (hp : p ∈ owned X r v) (h : i ∉ p.2) : prism p i d ∈ owned X r v := by
  obtain ⟨c,a,b⟩ := mem_owned.mp hp
  have inside := mem_cellsOn.mp c
  have hs (w) (hw : Corner p w) := step w (inside w hw) (corner_near hw a)
    ((fixed_coordinate hw h).trans (fixed_coordinate a h).symm)
  refine mem_owned.mpr ⟨mem_cellsOn.mpr ?_,(prism_corner h dz).mpr (Or.inl a),?_⟩
  · intro w hw
    rcases (prism_corner h dz).mp hw with e|⟨u,hu,rfl⟩
    · exact inside w e
    exact (hs u hu).1
  intro w hw
  rcases (prism_corner h dz).mp hw with e|⟨u,hu,rfl⟩
  · exact b w e
  exact (b u hu).trans (hs u hu).2.le

theorem own_flat (dz : d = 1 ∨ d = -1) (step : Backward X r v i d)
    (hp : p ∈ owned X r v) (h : i ∈ p.2) : flat p i d ∈ owned X r v := by
  let q := flat p i d
  have nh : i ∉ q.2 := notMem_erase _ _
  have e : prism q i d = p := prism_flat p i d h
  have all (w) : Corner p w ↔ Corner q w ∨ ∃ u, Corner q u ∧ w = move u i d := by
    have j := prism_corner (v := w) nh dz
    rw [e] at j
    exact j
  have lift (w) (hw : Corner q w) : Corner p w := (all w).mpr (Or.inl hw)
  obtain ⟨c,a,b⟩ := mem_owned.mp hp
  have m (w) (hw : Corner q w) : w ∈ X := mem_cellsOn.mp c _ (lift _ hw)
  refine mem_owned.mpr ⟨mem_cellsOn.mpr m,?_,fun w hw => b w (lift _ hw)⟩
  rcases (all v).mp a with l|⟨w,hw,ev⟩
  · exact l
  have dec : r (move v i (-d)) < r v := step (by rw [ev,move_move]; exact m w hw)
  have inv : move v i (-d) = w := by rw [ev,move_move]
  rw [inv] at dec
  exact (dec.not_le (b _ (lift _ hw))).elim

theorem cancel_count (dz : d = 1 ∨ d = -1) (step : Forward X r v i d)
    (back : Backward X r v i d) : count X r v = 0 := by
  let P := fun p : Cell => i ∉ p.2
  have eq : (∑ p ∈ (owned X r v).filter P, weight p) =
      ∑ p ∈ (owned X r v).filter (fun p => ¬P p), -weight p := by
    apply sum_bij' (fun p _ => prism p i d) (fun p _ => flat p i d)
    · intro p hp
      obtain ⟨q,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨own_prism dz step q h,not_not.mpr (mem_insert_self _ _)⟩
    · intro p hp
      obtain ⟨q,h⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨own_flat dz back q (not_not.mp h),notMem_erase _ _⟩
    · exact fun p hp => flat_prism p i d (mem_filter.mp hp).2
    · exact fun p hp => prism_flat p i d (not_not.mp (mem_filter.mp hp).2)
    intro p hp
    rw [weight_prism _ _ _ (mem_filter.mp hp).2,neg_neg]
  rw [sum_neg_distrib] at eq
  unfold count
  rw [← sum_filter_add_sum_filter_not (owned X r v) P weight,eq,neg_add_cancel]

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
