import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# A parity calculation on cubes of arbitrary finite dimension

A face is specified by its lower corner and active axes. Discrete
differences commute. The two orders of deleting a pair of axes
therefore cancel over the field with two elements. This gives a
closed cochain made from an ordered list of binary vertex labels.
-/

namespace SquarePeg.Cubical
open Finset

abbrev Bit := ZMod 2
abbrev Node (ι : Type*) := ι → ℕ
abbrev Form (ι : Type*) := Finset ι → Node ι → Bit

variable {ι : Type*} [DecidableEq ι]

/-- A move in a single lattice direction. -/
def axis (i : ι) (n : ℕ) : Node ι := fun j => if j = i then n else 0

@[simp] theorem axis_apply (i : ι) (n : ℕ) : axis i n i = n := by simp [axis]

theorem axis_off {i j : ι} (h : j ≠ i) (n : ℕ) : axis i n j = 0 := if_neg h

@[simp] theorem axis_zero (i : ι) : axis i 0 = 0 := by ext; simp [axis]

theorem axis_add (i : ι) (m n : ℕ) : axis i (m+n) = axis i m + axis i n := by
  ext j
  simp only [axis,Pi.add_apply]
  split <;> simp

def diff (i : ι) (f : Node ι → Bit) (x : Node ι) : Bit :=
  f (x + axis i 1) - f x

def cob (G : Form ι) : Form ι := fun s x =>
  ∑ i ∈ s, diff i (G (s.erase i)) x

theorem diff_comm (i j : ι) (f : Node ι → Bit) (x : Node ι) :
    diff i (diff j f) x = diff j (diff i f) x := by
  unfold diff
  rw [add_right_comm x (axis i 1)]
  ring

private theorem twice (a : Bit) : a+a = 0 := by
  simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel a

theorem cob_cob (G : Form ι) (s : Finset ι) (x : Node ι) : cob (cob G) s x = 0 := by
  let t (i j : ι) := if j ≠ i then
    diff i (diff j (G ((s.erase i).erase j))) x else 0
  have ht : cob (cob G) s x = ∑ p ∈ s ×ˢ s, t p.1 p.2 := by
    rw [sum_product']
    apply sum_congr rfl
    intro i _
    conv_lhs =>
      unfold diff
      unfold cob
      rw [← sum_sub_distrib]
    have he : s.erase i = s.filter (fun j => j ≠ i) := by ext; simp [and_comm]
    simp only [he,sum_filter,t,diff]
  rw [ht]
  refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    change t i j + t j i = 0
    by_cases h : j = i
    · subst j; simp [t]
    simp only [t,if_pos h,if_pos (Ne.symm h)]
    rw [erase_right_comm,diff_comm i j]
    exact twice _
  · rintro ⟨i,j⟩ _ hn he
    have h : j = i := congrArg Prod.fst he
    subst j
    exact hn (by simp [t])
  · intro p hp
    exact mem_product.mpr (mem_product.mp hp).symm
  · intro p _
    exact Prod.swap_swap p

/-- The order of the labels is fixed, independent of the order in
which the cube directions are summed. -/
def charge (f : ι → Node ι → Bit) : List ι → Form ι
  | [] => fun _ _ => 1
  | i :: l => cob (fun s x => f i x * charge f l s x)

theorem charge_closed (f : ι → Node ι → Bit) (l : List ι) (s : Finset ι) (x : Node ι) :
    cob (charge f l) s x = 0 := by
  cases l with
  | nil => simp [cob,diff,charge]
  | cons => rw [charge,cob_cob]

/-- The vertices of one face, with active directions in s. -/
def Corner (s : Finset ι) (x y : Node ι) : Prop :=
  ∀ i, x i ≤ y i ∧ y i ≤ x i + 1 ∧ (i ∉ s → y i = x i)

variable {i : ι} {s : Finset ι} {x y : Node ι}

omit [DecidableEq ι] in
theorem Corner.base (s : Finset ι) (x : Node ι) : Corner s x x :=
  fun _ => ⟨le_rfl,Nat.le_succ _,fun _ => rfl⟩

theorem Corner.top (hi : i ∈ s) (x : Node ι) : Corner s x (x + axis i 1) := by
  intro j
  by_cases h : j = i
  · subst j
    simp [hi]
  simp [axis_off h]

theorem Corner.of_bot (h : Corner (s.erase i) x y) : Corner s x y := by
  intro j
  obtain ⟨ha,hb,hc⟩ := h j
  exact ⟨ha,hb,fun hj => hc (fun he => hj (mem_of_mem_erase he))⟩

theorem Corner.of_top (hi : i ∈ s) (h : Corner (s.erase i) (x + axis i 1) y) :
    Corner s x y := by
  intro j
  obtain ⟨ha,hb,hc⟩ := h j
  by_cases he : j = i
  · subst j
    rw [hc (notMem_erase _ _)]
    simp [hi]
  simp only [Pi.add_apply,axis_off he,add_zero] at ha hb hc
  exact ⟨ha,hb,fun hj => hc (fun hx => hj (mem_of_mem_erase hx))⟩

/-- A constant vertex label on a single face kills that face's charge. -/
theorem charge_zero {f : ι → Node ι → Bit} {l : List ι} {c : Bit}
    (hi : i ∈ l) (hc : ∀ y, Corner s x y → f i y = c) :
    charge f l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hi
  | cons j l ih =>
    rw [charge]
    rcases List.mem_cons.mp hi with rfl|hi
    · have he : cob (fun t z => f i z * charge f l t z) s x =
          c * cob (charge f l) s x := by
        rw [cob,cob,mul_sum]
        apply sum_congr rfl
        intro a ha
        simp only [diff,hc _ (Corner.top ha x),hc _ (Corner.base s x),mul_sub]
      rw [he,charge_closed,mul_zero]
    · apply sum_eq_zero
      intro a ha
      have hl : charge f l (s.erase a) x = 0 :=
        ih hi (fun y hy => hc y hy.of_bot)
      have hu : charge f l (s.erase a) (x+axis a 1) = 0 :=
        ih hi (fun y hy => hc y (hy.of_top ha))
      simp [diff,hl,hu]

end SquarePeg.Cubical
