import SquarePeg.CubicalParity

/-! # Summing a cubical charge and evaluating its boundary -/

namespace SquarePeg.Cubical
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Sum over the N cells in each listed direction from anchor x. -/
def box (N : ℕ) : List ι → (Node ι → Bit) → Node ι → Bit
  | [], f, x => f x
  | i::l, f, x => ∑ n ∈ range N, box N l f (x + axis i n)

variable {l r : List ι} {N : ℕ} {i : ι} {x : Node ι}

theorem box_perm (h : l.Perm r) (N : ℕ) (f : Node ι → Bit) (x : Node ι) :
    box N l f x = box N r f x := by
  induction h generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [box,ih]
  | swap i j l =>
    simp only [box]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    rw [add_right_comm]
  | trans _ _ h₁ h₂ => exact (h₁ x).trans (h₂ x)

theorem box_shift (N : ℕ) (l : List ι) (f : Node ι → Bit) (x y : Node ι) :
    box N l (fun z => f (z+y)) x = box N l f (x+y) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [box,ih]
    exact sum_congr rfl (fun n _ => by rw [add_right_comm])

theorem box_sub (N : ℕ) (l : List ι) (f g : Node ι → Bit) (x : Node ι) :
    box N l (fun z => f z - g z) x = box N l f x - box N l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [box,ih,sum_sub_distrib]

theorem box_sum {α : Type*} (N : ℕ) (l : List ι) (s : Finset α) (f : α → Node ι → Bit)
    (x : Node ι) :
    box N l (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, box N l (f i) x := by
  induction l generalizing x with
  | nil => simp [box]
  | cons i l ih =>
    simp only [box,ih]
    rw [sum_comm]

theorem box_slice {f g : Node ι → Bit} (hi : i ∉ l)
    (he : ∀ y : Node ι, y i = x i → f y = g y) :
    box N l f x = box N l g x := by
  induction l generalizing x with
  | nil => exact he x rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    apply sum_congr rfl
    intro n _
    apply ih hi.2
    intro y hy
    apply he
    simpa [axis_off hi.1] using hy

@[simp] theorem box_zero (N : ℕ) (l : List ι) (x : Node ι) :
    box N l (fun _ => 0) x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp [box,ih]

theorem box_diff (hi : i ∈ l) (N : ℕ) (f : Node ι → Bit) (x : Node ι) :
    box N l (diff i f) x =
      box N (l.erase i) f (x + axis i N) - box N (l.erase i) f x := by
  rw [box_perm (List.perm_cons_erase hi),box]
  let h (m : ℕ) := box N (l.erase i) f (x + axis i m)
  have he (m : ℕ) :
      box N (l.erase i) (diff i f) (x + axis i m) = h (m+1) - h m := by
    unfold diff h
    rw [box_sub,box_shift,axis_add,← add_assoc]
  simp only [he,sum_range_sub]
  simp [h]

/-- Telescoping reduces a sum of coboundaries to the outer faces. -/
theorem stokes (G : Form ι) (l : List ι) (x : Node ι) (N : ℕ) :
    box N l (cob G l.toFinset) x =
      ∑ i ∈ l.toFinset,
        (box N (l.erase i) (G (l.toFinset.erase i)) (x + axis i N) -
         box N (l.erase i) (G (l.toFinset.erase i)) x) := by
  unfold cob
  rw [box_sum]
  apply sum_congr rfl
  intro i hi
  exact box_diff (List.mem_toFinset.mp hi) N _ x

end SquarePeg.Cubical
