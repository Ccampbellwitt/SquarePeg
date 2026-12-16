import SquarePeg.StripPair
import Mathlib.Data.Real.Archimedean

/-!
# End order modulo a period

Use the lower-to-upper traces with first coordinates (a,h) and
(h+1,a). Opposite traces allow a common choice of lifted endpoints
with strict overlap unless a physical tip is already shared.
-/
noncomputable section
namespace SquarePeg.Tip

variable {a h b g : ℝ}

def forward (a h : ℝ) := bridge a h
def reverse (a h : ℝ) := bridge (h+1) a

def Shared (a h b g : ℝ) : Prop :=
  ∃ j : ℤ, a = b+j ∨ a = g+j ∨ h = b+j ∨ h = g+j

def Opposed (a h b g : ℝ) : Prop :=
  Apart (forward a h) (reverse b g) ∨ Apart (reverse a h) (forward b g)

def Parallel (a h b g : ℝ) : Prop :=
  Apart (forward a h) (forward b g) ∨ Apart (reverse a h) (reverse b g)

theorem end_order (s : Apart (forward a h) (reverse a h)) :
    a-1 ≤ h ∧ h ≤ a := by
  unfold forward reverse at s
  constructor
  · by_contra! t
    have u := s.symm.order 0 0 (by push_cast; linarith)
    push_cast at u
    linarith
  by_contra! t
  have u := s.order 0 0 (by push_cast; linarith)
  push_cast at u
  linarith

theorem Shared.common {γ : ℝ → ℂ} (per : Function.Periodic γ 1)
    (q : Shared a h b g) :
    γ a = γ b ∨ γ a = γ g ∨ γ h = γ b ∨ γ h = γ g := by
  obtain ⟨j,e⟩ := q
  have p (x : ℝ) : γ (x+j) = γ x := by simpa using per.int_mul j x
  rcases e with f|f|f|f
  · exact .inl (by rw [f,p])
  · exact .inr (.inl (by rw [f,p]))
  · exact .inr (.inr (.inl (by rw [f,p])))
  exact .inr (.inr (.inr (by rw [f,p])))

/-- One integer comparison suffices. No pocket, corner or strict
separation of the two ends within a single family is assumed. -/
theorem Opposed.overlap (s : Opposed a h b g) (ne : ¬ Shared a h b g) :
    ∃ j : ℤ, g+j < a ∧ h < b+j := by
  rcases s with s|s
  · let j := ⌊a-g⌋
    have l : g+j ≤ a := by linarith [show (j:ℝ) ≤ a-g from Int.floor_le _]
    have r : a < g+1+j := by linarith [show a-g < (j:ℝ)+1 from Int.lt_floor_add_one _]
    unfold forward reverse at s
    have t := s.order 0 j (by simpa using r)
    rw [Int.cast_zero,add_zero] at t
    exact ⟨j,l.lt_of_ne (fun e => ne ⟨j,.inr (.inl e.symm)⟩),
      t.lt_of_ne (fun e => ne ⟨j,.inr (.inr (.inl e))⟩)⟩
  let j := ⌊h-b⌋+1
  have l : h < b+j := by dsimp [j]; push_cast; linarith [Int.lt_floor_add_one (h-b)]
  have r : b+j ≤ h+1 := by dsimp [j]; push_cast; linarith [Int.floor_le (h-b)]
  have lt : b+j < h+1 := r.lt_of_ne (fun e => ne ⟨j-1,.inr (.inr (.inl (by
    push_cast; linarith)))⟩)
  unfold forward reverse at s
  have t := s.symm.order j 0 (by simpa using lt)
  rw [Int.cast_zero,add_zero] at t
  exact ⟨j,t.lt_of_ne (fun e => ne ⟨j,.inr (.inl e.symm)⟩),l⟩

theorem Parallel.ordered (s : Parallel a h b g) (ne : ¬ Shared a h b g) (j : ℤ) :
    (a < b+j ∧ h < g+j) ∨ (b+j < a ∧ g+j < h) := by
  have x := lt_or_gt_of_ne (show a ≠ b+j from fun e => ne ⟨j,.inl e⟩)
  have y := lt_or_gt_of_ne (show h ≠ g+j from fun e => ne ⟨j,.inr (.inr (.inr e))⟩)
  rcases s with s|s
  · unfold forward at s
    rcases x with lt|gt
    · have t := s.order 0 j (by simpa using lt)
      rw [Int.cast_zero,add_zero] at t
      exact .inl ⟨lt,y.resolve_right (not_lt.mpr t)⟩
    have t := s.symm.order j 0 (by simpa using gt)
    rw [Int.cast_zero,add_zero] at t
    exact .inr ⟨gt,y.resolve_left (not_lt.mpr t)⟩
  unfold reverse at s
  rcases y with lt|gt
  · have t := s.order 0 j (by push_cast; linarith)
    rw [Int.cast_zero,add_zero] at t
    exact .inl ⟨x.resolve_right (not_lt.mpr t),lt⟩
  have t := s.symm.order j 0 (by push_cast; linarith)
  rw [Int.cast_zero,add_zero] at t
  exact .inr ⟨x.resolve_left (not_lt.mpr t),gt⟩

end SquarePeg.Tip
