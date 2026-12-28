import SquarePeg.PairedDepthsOutward

/-! # Computing the total count from the three contributing faces -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Finset

variable {n : ℕ} {U m : Vec → ℝ} {D : Vec → Vec} {b c : ℝ}

/-- An end face contributes one, even for an arbitrary injective order,
once the surviving cells have been reduced to that face. -/
theorem end_total {r : Node → ℕ} {i : Axis} {k : ℤ}
    (inj : Set.InjOn r ↑(box n)) (lo : 0 ≤ k) (hi : k ≤ n)
    (out : ∀ v ∈ wall n i k, count (box n) r v = count (wall n i k) r v) :
    (∑ v ∈ wall n i k, count (box n) r v) = 1 := by
  rw [sum_congr rfl out, sum_count _ r (inj.mono (show ↑(wall n i k) ⊆ (box n : Set Node)
    from fun _ h => (mem_wall.mp h).1)),euler_wall n i lo hi]

/-- No connectivity or regularity assumptions enter this identity. -/
theorem boundary_sum {X A : Finset Node} (f : Node → ℤ) (hn : 0 < n)
    (sub : X ⊆ box n) (ma : A ⊆ box n)
    (ends : ∀ v ∈ box n, v 2 = 0 ∨ v 2 = n → v ∈ X)
    (away : ∀ v ∈ A, v 2 ≠ 0 ∧ v 2 ≠ n)
    (inside : ∀ v ∈ X, v 2 ≠ 0 → v 2 ≠ n → f v ≠ 0 → v ∈ A)
    (outside : ∀ v ∈ A, f v ≠ 0 → v ∈ X) :
    (∑ v ∈ X, f v) = (∑ v ∈ wall n 2 0, f v) + (∑ v ∈ wall n 2 n, f v) +
      ∑ v ∈ A, f v := by
  rw [sum_on sub f,sum_on (wall_sub _ _ 0) f,sum_on (wall_sub _ _ n) f,
    sum_on ma f,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  by_cases l : v 2 = 0
  · have h : v 2 ≠ n := by omega
    have a : v ∉ A := fun j => (away v j).1 l
    simp only [mem_wall,hv,true_and,if_pos l,if_neg h,if_neg a,
      if_pos (ends v hv (Or.inl l)),add_zero]
  by_cases h : v 2 = n
  · have a : v ∉ A := fun j => (away v j).2 h
    simp only [mem_wall,hv,true_and,if_neg l,if_pos h,if_neg a,
      if_pos (ends v hv (Or.inr h)),zero_add,add_zero]
  simp only [mem_wall,hv,true_and,if_neg l,if_neg h,zero_add]
  by_cases z : f v = 0
  · simp [z]
  simp only [show v ∈ X ↔ v ∈ A from ⟨fun e => inside v e l h z,fun e => outside v e z⟩]


theorem fine_total (reg : RegularBox U D) (sel : Selected D m) (h : Margins U D b c) :
    ∀ᶠ n in fine, euler (high U n c) = 2 := by
  filter_upwards [fine_pos, fine_left reg, fine_right reg, fine_top reg sel,
    fine_transport reg sel, fine_summit reg sel h.pos, fine_segment reg sel h]
    with n hn left right top transport summit seg
  obtain ⟨r,inj,ord⟩ := exists_rank (box n) (U ∘ sample n)
  have sum : (∑ v ∈ high U n c, count (box n) r v) = euler (high U n c) :=
    sum_above c ord inj
  have l := end_total (i := 2) (k := 0) inj le_rfl (by omega)
    (fun v hv => left v hv r ord)
  have a := end_total (i := 2) (k := n) inj (by omega) le_rfl
    (fun v hv => right v hv r ord)
  have b0 : (∑ v ∈ mask n 1 m, count (box n) r v) = 0 :=
    (sum_congr rfl (fun v hv => top v hv r ord)).trans (transport r inj ord)
  have sub : mask n 1 m ⊆ box n := fun _ e => (mem_wall.mp (mem_mask.mp e).1).1
  rw [← sum, boundary_sum _ hn (high_sub _ _ _) sub (fine_ends h.ends hn)
      (fun _ hv => away_ends sel hn hv) _ _,l,a,b0]
  · norm_num
  · intro v hv d e ne
    exact summit v hv d e (fun z => ne (z.zero (mem_high.mp hv).1 ord))
  intro v hv ne
  exact (seg v hv (fun z => ne (z.zero (sub hv) ord))).mem (sub hv)

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
