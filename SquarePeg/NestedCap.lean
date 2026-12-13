import SquarePeg.PassageTransfer

namespace SquarePeg.NestedCap

/-- Three different changes of a Boolean comparison yield alternating
witnesses, even when the changes are not consecutive. -/
theorem alternating (f : ℕ → Bool) (i j k : ℕ) (hij : i < j) (hjk : j < k)
    (hi : f i ≠ f (i+1)) (hj : f j ≠ f (j+1)) (hk : f k ≠ f (k+1)) :
    ∃ b c d : ℕ, i < b ∧ b < c ∧ c < d ∧ d ≤ k+1 ∧
      f i ≠ f b ∧ f b ≠ f c ∧ f c ≠ f d := by
  have step : ∀ a z : ℕ, a ≤ z → f z ≠ f (z+1) →
      ∃ y, a < y ∧ y ≤ z+1 ∧ f a ≠ f y := by
    intro a z h hz
    by_cases he : f a = f z
    · exact ⟨z+1, by omega, le_rfl, by rw [he]; exact hz⟩
    · exact ⟨z, by by_contra! h'; exact he (by rw [show a = z by omega]), by omega, he⟩
  obtain ⟨c,hc,hc',hne⟩ := step (i+1) j hij hj
  obtain ⟨d,hd,hd',hne'⟩ := step c k (by omega) hk
  exact ⟨i+1,c,d,by omega,hc,hd,hd',hi,hne,hne'⟩

/-- In turns, one of two separated windows avoids both endpoint lifts. -/
theorem safe_window (W α β : ℝ) (hw : 6 ≤ W) (hb : W/2-1/4 ≤ β) :
    ∃ l : ℝ, W/10 ≤ l ∧ l+W/40 ≤ 11*W/40 ∧
      ∀ x ∈ Set.Icc l (l+W/40), W/16 ≤ |x-α| ∧ W/8 ≤ β-x := by
  by_cases h : α ≤ 3*W/16
  · refine ⟨W/4,by linarith,by linarith,?_⟩
    rintro x ⟨hx,hx'⟩
    exact ⟨le_abs.mpr (Or.inl (by linarith)), by linarith⟩
  · refine ⟨W/10,by linarith,by linarith,?_⟩
    rintro x ⟨hx,hx'⟩
    exact ⟨le_abs.mpr (Or.inr (by linarith)), by linarith⟩

/-- Whole cap and both legs, plus first/last comparison cuts. -/
theorem joint_budget (B : ℕ) (h : 1 ≤ B) :
    3*(2*((B^2+1)*(2*B+1))+1) + 4*B^2 + 4*B ≤ 47*B^3 := by
  have hb := PassageTransfer.passage_budget B h
  have hs : B ≤ B^2 := by nlinarith
  have ht : B^2 ≤ B^3 := by nlinarith [Nat.mul_le_mul_right B hs]
  omega

end SquarePeg.NestedCap

namespace SquarePeg.NestedCap

/-- A three-m span around a common probe supplies an integer-ended
window without using a fraction of a turn beyond the safe range. -/
theorem probe_window (x y j m : ℝ) (h : 3*m ≤ y-x) (hx : x ≤ j) (hy : j ≤ y) :
    (x ≤ j-m ∧ j ≤ y) ∨ (x ≤ j ∧ j+m ≤ y) := by
  by_cases hleft : x ≤ j-m
  · exact Or.inl ⟨hleft,hy⟩
  · exact Or.inr ⟨hx,by linarith⟩

/-- Even after a choice of orientation, the combined partitions have
room for m caps from the short half of the probe family. -/
theorem orientation_room (m B V : ℕ) (hm : 3 ≤ m) (hb : B = m^3)
    (hv : V ≤ 47*B^3) : 2*V*m ≤ 62*m^11 := by
  calc
    _ ≤ 2*(47*B^3)*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)
    _ = 94*m^10 := by rw [hb]; ring
    _ ≤ (62*m)*m^10 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end SquarePeg.NestedCap
