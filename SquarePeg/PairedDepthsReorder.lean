import SquarePeg.PairedDepthsOwnership
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int

/-! # Transport of a masked cell count by inserting vertices in priority order -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Finset

private theorem same_count {X : Finset Node} {x : Node} {r s : Node → ℕ}
    (cmp : ∀ w ∈ X, (∀ i, |w i - x i| ≤ 1) → (r x ≤ r w ↔ s x ≤ s w)) :
    count X r x = count X s x := by
  have eq : owned X r x = owned X s x := by
    ext p
    rw [mem_owned, mem_owned]
    refine and_congr_right fun hp => ?_
    unfold Owns
    refine and_congr_right fun hx => forall_congr' fun w => forall_congr' fun hw => ?_
    apply cmp w (mem_cellsOn.mp hp w hw)
    intro i
    have a := hx i
    have b := hw i
    rw [abs_le]
    omega
  unfold count
  rw [eq]

private def priority (r s : Node → ℕ) (n : ℕ) (x : Node) :=
  if s x < n then s x else n + r x

private theorem changed {X : Finset Node} {x : Node} (hx : x ∈ X)
    {r s : Node → ℕ} {n : ℕ}
    (ne : count X (priority r s n) x ≠ count X (priority r s (n+1)) x) :
    ∃ w ∈ X, s w = n ∧ ∀ i, |w i - x i| ≤ 1 := by
  by_contra h
  apply ne
  apply same_count
  intro w hw d
  have h₁ : s x ≠ n := fun e => h ⟨x,hx,e,fun i => by simp⟩
  have h₂ : s w ≠ n := fun e => h ⟨w,hw,e,d⟩
  unfold priority
  split_ifs <;> omega

theorem transport_count (X A : Finset Node) (sub : A ⊆ X) (r s : Node → ℕ)
    (ir : Set.InjOn r ↑X) (is' : Set.InjOn s ↑X)
    (cancel : ∀ u : Node → ℕ, Set.InjOn u ↑X →
      (∀ a ∈ X, ∀ b ∈ X, r a < r b → s a < s b → u a < u b) →
      ∀ x ∈ X, (∃ y ∈ X, ∃ z ∈ X, (∀ i, |y i - x i| ≤ 2) ∧
        (∀ i, |z i - x i| ≤ 2) ∧ y ∈ A ∧ z ∉ A) → count X u x = 0) :
    (∑ x ∈ A, count X r x) = ∑ x ∈ A, count X s x := by
  classical
  let u := priority r s
  have inj (n : ℕ) : Set.InjOn (u n) ↑X := by
    intro a ha b hb e
    by_contra ne
    have dr : r a ≠ r b := fun h => ne (ir ha hb h)
    have ds : s a ≠ s b := fun h => ne (is' ha hb h)
    unfold u priority at e
    split_ifs at e <;> omega
  have keep (n : ℕ) : ∀ a ∈ X, ∀ b ∈ X, r a < r b → s a < s b → u n a < u n b := by
    intro a _ b _ hr hs
    unfold u priority
    split_ifs <;> omega
  have alln (n : ℕ) : (∑ x ∈ A, count X r x) = ∑ x ∈ A, count X (u n) x := by
    induction n with
    | zero =>
      have e : u 0 = r := by funext x; simp [u, priority]
      rw [e]
    | succ n ih =>
      rw [ih]
      by_cases h : ∀ x ∈ A, count X (u n) x = count X (u (n+1)) x
      · exact sum_congr rfl h
      push_neg at h
      obtain ⟨x,hx,ne⟩ := h
      have hx' := sub hx
      obtain ⟨w,hw,ew,dw⟩ := changed hx' ne
      have outside : (∑ z ∈ X \ A, count X (u n) z) = ∑ z ∈ X \ A, count X (u (n+1)) z := by
        apply sum_congr rfl
        intro z hz
        obtain ⟨hz',nz⟩ := mem_sdiff.mp hz
        by_contra hn
        obtain ⟨v,hv,ev,dv⟩ := changed hz' hn
        have eq : v = w := is' hv hw (ev.trans ew.symm)
        subst v
        have dist : ∀ i, |z i - x i| ≤ 2 := by
          intro i
          have d := dw i
          have e := dv i
          rw [abs_le] at d e ⊢
          omega
        have zero (k : ℕ) := cancel (u k) (inj k) (keep k) x hx'
          ⟨x,hx',z,hz',fun i => by simp,dist,hx,nz⟩
        exact ne ((zero n).trans (zero (n+1)).symm)
      have total := (sum_count X (u n) (inj n)).trans (sum_count X (u (n+1)) (inj (n+1))).symm
      rw [← sum_sdiff sub, ← sum_sdiff (f := count X (u (n+1))) sub, outside] at total
      exact add_left_cancel total
  let N := X.sup s + 1
  have eq (x : Node) (hx : x ∈ X) : u N x = s x :=
    if_pos (Nat.lt_succ_of_le (le_sup (f := s) hx))
  rw [alln N]
  apply sum_congr rfl
  intro x hx
  apply same_count
  intro w hw _
  rw [eq x (sub hx), eq w hw]

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
