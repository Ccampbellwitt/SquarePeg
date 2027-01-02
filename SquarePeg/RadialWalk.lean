import SquarePeg.RadialDrift
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Integer weights on successive component choices

A bounded number of comparisons in the background controls walks of
arbitrary length. We use a directed graph, with no determinism or
reversibility assumption on the possible transfers.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Real Set

variable {I : Type*}

/-- A walk with a specified number of steps and total integer weight. -/
inductive Walk (E : I → I → ℤ → Prop) : I → I → ℕ → ℤ → Prop
  | nil (i : I) : Walk E i i 0 0
  | cons {i j l : I} {k h : ℤ} {n : ℕ} (edge : E i j k) (tail : Walk E j l n h) :
      Walk E i l (n+1) (k+h)

namespace Walk
variable {E : I → I → ℤ → Prop} {i j l : I} {k h : ℤ} {n m : ℕ}

theorem concat (u : Walk E i j n k) (v : Walk E j l m h) :
    Walk E i l (n+m) (k+h) := by
  induction u with
  | nil => simpa using v
  | cons e _ ih =>
    rw [Nat.succ_add,add_assoc]
    exact .cons e (ih v)

theorem reps (u : Walk E i i n k) (p : ℕ) :
    Walk E i i (p*n) (p*k) := by
  induction p with
  | zero => simpa using (Walk.nil (E := E) i)
  | succ p ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ih.concat u

private theorem windows (u : Walk E i j n k) :
    ∃ v : ℕ → I, ∃ w : ℕ → ℤ, v 0 = i ∧ w 0 = 0 ∧ v n = j ∧ w n = k ∧
      ∀ p q : ℕ, p ≤ q → q ≤ n → Walk E (v p) (v q) (q-p) (w q - w p) := by
  induction u with
  | nil i =>
    refine ⟨fun _ => i,fun _ => 0,rfl,rfl,rfl,rfl,?_⟩
    intro p q hp hq
    simp only [show q-p=0 by omega,sub_self]
    exact .nil i
  | @cons i j l k h n e _ ih =>
    obtain ⟨v,w,hv,hw,hv',hw',hs⟩ := ih
    let f : ℕ → I := fun t => Nat.casesOn t i v
    let g : ℕ → ℤ := fun t => Nat.casesOn t 0 (fun t => k + w t)
    refine ⟨f,g,rfl,rfl,hv',show k+w n = k+h by rw [hw'],?_⟩
    rintro (_|p) (_|q) hp hq
    · simpa using (Walk.nil (E := E) (f 0))
    · have ht := hs 0 q (Nat.zero_le _) (by omega)
      rw [hv,hw,sub_zero,Nat.sub_zero] at ht
      change Walk E i (v q) (q+1-0) (k+w q-0)
      rw [sub_zero,Nat.sub_zero]
      exact .cons e ht
    · omega
    · change Walk E (v p) (v q) (q+1-(p+1)) (k+w q-(k+w p))
      rw [Nat.succ_sub_succ_eq_sub,add_sub_add_left_eq_sub]
      exact hs p q (by omega) (by omega)

variable [Fintype I]

/-- Delete one closed subwalk, using only the first card(I)+1 vertices. -/
theorem shorten (u : Walk E i j n k) (hn : Fintype.card I ≤ n)
    (hz : ∀ {x : I} {r : ℕ} {s : ℤ}, Walk E x x r s → r ≤ Fintype.card I → s = 0) :
    ∃ m < n, Walk E i j m k := by
  obtain ⟨v,w,hv,hw,hv',hw',hs⟩ := u.windows
  have dup : ∃ p q : ℕ, p < q ∧ q ≤ Fintype.card I ∧ v p = v q := by
    obtain ⟨p,q,hpq,h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x : Fin (Fintype.card I + 1) => v x) (by simp)
    rcases lt_or_gt_of_ne hpq with he|he
    · exact ⟨p,q,he, Nat.le_of_lt_succ q.isLt,h⟩
    · exact ⟨q,p,he, Nat.le_of_lt_succ p.isLt,h.symm⟩
  obtain ⟨p,q,hpq,hq,he⟩ := dup
  have hp := hs 0 p (by omega) (by omega)
  have hl := hs p q hpq.le (by omega)
  have ht := hs q n (by omega) le_rfl
  rw [hv,he,hw,Nat.sub_zero,sub_zero] at hp
  rw [he] at hl
  rw [hv',hw'] at ht
  have h0 := hz hl (by omega)
  have hm := hp.concat ht
  rw [show w p + (k-w q) = k by omega] at hm
  exact ⟨_,by omega,hm⟩

/-- It suffices to bound walks of length at most N times the number
of vertices, as long as N strictly exceeds the real bound. -/
theorem bound_of_short {R : ℝ} {N : ℕ} (hN : R < (N : ℝ)) (hp : 0 < N)
    (hs : ∀ {x y : I} {r : ℕ} {s : ℤ}, Walk E x y r s → r ≤ N * Fintype.card I →
      |(s : ℝ) * π| ≤ R) (u : Walk E i j n k) : |(k : ℝ) * π| ≤ R := by
  have hz {x : I} {r : ℕ} {s : ℤ} (p : Walk E x x r s) (hr : r ≤ Fintype.card I) :
      s = 0 := by
    have hb := hs (p.reps N) (Nat.mul_le_mul_left N hr)
    push_cast at hb
    rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_pos pi_pos] at hb
    by_contra hn
    have hlo : (1 : ℝ) ≤ |(s : ℝ)| := by
      have hv : (1 : ℤ) ≤ |s| := by have hvp := abs_pos.mpr hn; omega
      exact_mod_cast hv
    have ht : 1 ≤ |(s : ℝ)| * π :=
      one_le_mul_of_one_le_of_one_le hlo (by linarith [pi_gt_three])
    have hw := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N)
    linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n (Fintype.card I) with h|h
    · exact hs u (h.le.trans (by simpa using Nat.mul_le_mul_right (Fintype.card I) hp))
    obtain ⟨m,hm,v⟩ := u.shorten h hz
    exact ih m hm v

end Walk
end SquarePeg.RadialPhase
