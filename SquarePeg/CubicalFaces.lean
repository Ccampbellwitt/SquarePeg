import SquarePeg.CubicalSum

/-!
# Opposite labels on opposite faces give total parity one

The labels may be completely arbitrary away from the distinguished
faces. No orientation, nonvanishing at vertices or genericity is used.
-/

namespace SquarePeg.Cubical
open Finset

variable {ι : Type*} [DecidableEq ι] {f : ι → Node ι → Bit} {N : ℕ}
    {l : List ι} {x : Node ι}

/-- Cover all lattice extensions of both faces, so upper coordinates
outside the box may be handled by clipping. -/
def Sides (N : ℕ) (f : ι → Node ι → Bit) : Prop :=
  ∀ (i : ι) (y : Node ι), (y i = 0 → f i y = 0) ∧ (y i = N → f i y = 1)

private theorem other_face (n : l.Nodup) {j : ι} (tail : List ι) (hj : j ∈ tail)
    (c : Bit) (hf : ∀ y : Node ι, y j = x j → f j y = c) (g : Node ι → Bit) :
    box N (l.erase j) (fun z => g z * charge f tail (l.toFinset.erase j) z) x = 0 := by
  rw [← box_zero N (l.erase j) x]
  apply box_slice n.not_mem_erase
  intro y hy
  have he : charge f tail (l.toFinset.erase j) y = 0 := by
    apply charge_zero (c := c) hj
    intro z hz
    exact hf z (((hz j).2.2 (notMem_erase _ _)).trans hy)
  rw [he,mul_zero]

theorem total_charge (n : l.Nodup) (hf : Sides N f) (hx : ∀ i ∈ l, x i = 0) :
    box N l (charge f l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have hx₀ := hx i (List.mem_cons_self ..)
    have hn : i ∉ l.toFinset := by simpa using n.notMem
    have hN : (x + axis i N) i = N := by simp [hx₀]
    rw [charge,stokes,sum_eq_single_of_mem i (by simp)]
    · rw [List.erase_cons_head,List.toFinset_cons,erase_insert hn]
      have hi : box N l (fun z => f i z * charge f l l.toFinset z) (x + axis i N) =
          box N l (charge f l l.toFinset) (x + axis i N) := by
        apply box_slice n.notMem
        intro y hy
        rw [(hf i y).2 (hy.trans hN),one_mul]
      have lo : box N l (fun z => f i z * charge f l l.toFinset z) x =
          box N l (fun _ => 0) x := by
        apply box_slice n.notMem
        intro y hy
        rw [(hf i y).1 (hy.trans hx₀),zero_mul]
      rw [hi,lo,box_zero,sub_zero]
      apply ih (List.nodup_cons.mp n).2
      intro j hj
      have he : j ≠ i := fun h => n.notMem (h ▸ hj)
      simp [axis_off he,hx j (List.mem_cons_of_mem _ hj)]
    · intro j hj hji
      have hj' := List.mem_toFinset.mp hj
      have ht : j ∈ l := (List.mem_cons.mp hj').resolve_left hji
      have he : (x + axis j N) j = N := by simp [hx j hj']
      have hh := other_face (N := N) (x := x+axis j N) n l ht 1
        (fun y hy => (hf j y).2 (hy.trans he)) (f i)
      have hl := other_face (N := N) (x := x) n l ht 0
        (fun y hy => (hf j y).1 (hy.trans (hx j hj'))) (f i)
      rw [hh,hl,sub_zero]

theorem box_witness {g : Node ι → Bit} (n : l.Nodup) (hx : ∀ i ∈ l, x i = 0)
    (hg : box N l g x ≠ 0) :
    ∃ y : Node ι, g y ≠ 0 ∧ (∀ i ∈ l, y i < N) ∧ (∀ i ∉ l, y i = x i) := by
  induction l generalizing x with
  | nil => exact ⟨x,hg,by simp,fun _ _ => rfl⟩
  | cons i l ih =>
    rw [box] at hg
    obtain ⟨k,hk,h⟩ := exists_ne_zero_of_sum_ne_zero hg
    have ht (j : ι) (hj : j ∈ l) : (x + axis i k) j = 0 := by
      have he : j ≠ i := fun e => n.notMem (e ▸ hj)
      simp [axis_off he,hx j (List.mem_cons_of_mem _ hj)]
    obtain ⟨y,hy,hl,hr⟩ := ih (List.nodup_cons.mp n).2 ht h
    refine ⟨y,hy,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · rw [hr j n.notMem,Pi.add_apply,axis_apply,hx j (List.mem_cons_self ..),zero_add]
        exact mem_range.mp hk
      exact hl j hj
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [hr j hj.2,Pi.add_apply,axis_off hj.1,add_zero]

/-- A single cell sees a variation in every prescribed label. -/
theorem colored_cell (n : l.Nodup) (hf : Sides N f) :
    ∃ x : Node ι, (∀ i ∈ l, x i < N) ∧
      ∀ i ∈ l, ∃ y, Corner l.toFinset x y ∧ f i y ≠ f i x := by
  have h := total_charge (x := 0) n hf (fun _ _ => rfl)
  obtain ⟨x,hx,hb,_⟩ := box_witness n (fun _ _ => rfl) (h ▸ one_ne_zero :
    box N l (charge f l l.toFinset) 0 ≠ 0)
  refine ⟨x,hb,?_⟩
  intro i hi
  by_contra! hn
  exact hx (charge_zero hi hn)

end SquarePeg.Cubical
