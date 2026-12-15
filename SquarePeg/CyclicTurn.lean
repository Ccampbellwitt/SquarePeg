import Mathlib.Data.Fintype.BigOperators

namespace SquarePeg.CyclicTurn

variable {L : Type*}

/-- On a finite rotation-closed support, the alternating charge identity
makes each orbit of size two or four contribute an even integer. -/
theorem odd_fixed (R : L → L) (w : L → ℤ)
    (period : ∀ x, R (R (R (R x))) = x)
    (balance : ∀ x, w x - w (R x) + w (R (R x)) - w (R (R (R x))) = 0)
    (s : Finset L) (closed : ∀ x ∈ s, R x ∈ s)
    (odd : (∑ x ∈ s, w x) % 2 = 1) :
    ∃ x ∈ s, R x = x ∧ w x % 2 = 1 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show s ≠ ∅ by intro h; simp [h] at odd)
    let o : Finset L := {x, R x, R (R x), R (R (R x))}
    have ho : x ∈ o := by simp [o]
    have sub : o ⊆ s := by
      intro y hy
      simp only [o, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hx
      · exact closed _ hx
      · exact closed _ (closed _ hx)
      · exact closed _ (closed _ (closed _ hx))
    have strict : s \ o ⊂ s := by
      refine Finset.ssubset_def.mpr ⟨Finset.sdiff_subset, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h hx)).2 ho
    have rest : ∀ y ∈ s \ o, R y ∈ s \ o := by
      intro y hy
      obtain ⟨hys, hyo⟩ := Finset.mem_sdiff.mp hy
      refine Finset.mem_sdiff.mpr ⟨closed _ hys, fun h => hyo ?_⟩
      have h' := period y
      simp only [o, Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h | h <;> rw [h] at h'
      · exact Or.inr (Or.inr (Or.inr h'.symm))
      · rw [period x] at h'
        exact Or.inl h'.symm
      · rw [period x] at h'
        exact Or.inr (Or.inl h'.symm)
      · rw [period x] at h'
        exact Or.inr (Or.inr (Or.inl h'.symm))
    by_cases fixed : R x = x ∧ w x % 2 = 1
    · exact ⟨x, hx, fixed⟩
    have even : (∑ y ∈ o, w y) % 2 = 0 := by
      have eq := balance x
      by_cases h : R x = x
      · have bad : w x % 2 ≠ 1 := fun hw => fixed ⟨h, hw⟩
        simp [o, h]
        omega
      by_cases h2 : R (R x) = x
      · rw [h2] at eq
        simp [o, h2, h, Ne.symm h]
        omega
      have inj : Function.Injective R := by
        intro a b hab
        simpa only [period] using congrArg (fun z => R (R (R z))) hab
      have h3 : R (R (R x)) ≠ x := by
        intro e
        exact h (by simpa only [period] using (congrArg R e).symm)
      have h01 := Ne.symm h
      have h12 := inj.ne h01
      have h23 := inj.ne h12
      have h13 := inj.ne (Ne.symm h2)
      simp [o, Finset.sum_insert, h01, Ne.symm h2, Ne.symm h3, h12, h13, h23]
      omega
    have split := Finset.sum_sdiff (f := w) sub
    obtain ⟨y, hy, fy⟩ := ih _ strict rest (by omega)
    exact ⟨y, (Finset.mem_sdiff.mp hy).1, fy⟩

/-- An odd cyclic charge therefore occurs at a forward label with all
four integer turns zero. -/
theorem forward_zero [Fintype L] (R : L → L) (w : L → ℤ)
    (period : ∀ x, R (R (R (R x))) = x)
    (balance : ∀ x, w x - w (R x) + w (R (R x)) - w (R (R (R x))) = 0)
    (odd : (∑ x, w x) % 2 = 1)
    (σ a b c d : L → ℤ) (sign : ∀ x, σ x = 1 ∨ σ x = -1)
    (turn : ∀ x, a x + b x + c x + d x = σ x - 1)
    (rotate : ∀ x, a (R x) = b x ∧ b (R x) = c x ∧ c (R x) = d x ∧ d (R x) = a x) :
    ∃ x, R x = x ∧ w x % 2 = 1 ∧ σ x = 1 ∧
      a x = 0 ∧ b x = 0 ∧ c x = 0 ∧ d x = 0 := by
  obtain ⟨x, _, fx, wx⟩ := odd_fixed R w period balance Finset.univ
    (fun _ _ => Finset.mem_univ _) odd
  have rot := rotate x
  rw [fx] at rot
  have := sign x
  have sum := turn x
  refine ⟨x, fx, wx, ?_⟩
  omega

end SquarePeg.CyclicTurn
