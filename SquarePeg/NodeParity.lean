import SquarePeg.NodeDescent

/-!
# Detect a nonzero winding in a finite sequence of covers

The exit sheet records the parity of the full exponent of a letter.
Choosing one of the two lifts saves at least half of its occurrences.
-/

namespace SquarePeg.PegScale.NodeWord
variable {α : Type} [DecidableEq α]

def index (a : α) : Word α → ℤ
  | [] => 0
  | (x,s) :: w => (if x = a then if s then 1 else -1 else 0) + index a w

def occurrences (a : α) : Word α → ℕ
  | [] => 0
  | (x,_) :: w => (if x = a then 1 else 0) + occurrences a w

theorem exit_formula (a : α) (b : Bool) (w : Word α) :
    ∃ k : ℤ, index a w + b.toNat = 2*k + (read a b w).1.toNat := by
  induction w generalizing b with
  | nil => exact ⟨0,by simp [index,read]⟩
  | cons x w ih =>
    obtain ⟨x,s⟩ := x
    obtain ⟨k,e⟩ := ih (step a b (x,s)).1
    by_cases h : x = a
    · cases b <;> cases s <;> simp [index,read,step,h] at e ⊢
      · exact ⟨k-1,by omega⟩
      · exact ⟨k,by omega⟩
      · exact ⟨k,by omega⟩
      · exact ⟨k+1,by omega⟩
    · exact ⟨k,by simpa [index,read,step,h] using e⟩

theorem closes_of_zero (a : α) (b : Bool) (w : Word α) (h : index a w = 0) :
    (read a b w).1 = b := by
  obtain ⟨k,e⟩ := exit_formula a b w
  rw [h] at e
  cases q : (read a b w).1 <;> rw [q] at e <;> cases b <;> simp at e ⊢ <;> omega

theorem combined (a : α) (b : Bool) (w : Word α) :
    (read a b w).2.length + (read a (!b) w).2.length + occurrences a w =
      2*w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨x,s⟩ := x
    have i := ih true
    simp only [Bool.not_true] at i
    by_cases h : x = a <;> cases s <;> cases b <;>
      simp [read,step,h,occurrences] <;> omega

theorem one_sheet (a : α) (w : Word α) :
    ∃ b, 2*(read a b w).2.length + occurrences a w ≤ 2*w.length := by
  have i := combined a true w
  cases le_total (read a true w).2.length (read a false w).2.length with
  | inl e => exact ⟨true,by simp at i; omega⟩
  | inr e => exact ⟨false,by simp at i; omega⟩

/-- At depth zero nothing is tested. Each level requires zero integral
winding on its current word and continues on both lifts. -/
def uncharged : ℕ → {α : Type} → [DecidableEq α] → Word α → Prop
  | 0, _, _, _ => True
  | n+1, _, _, w => ∀ a, index a w = 0 ∧ ∀ b, uncharged n (read a b w).2

theorem uncharged_survives (n : ℕ) (w : Word α) (h : uncharged n w) :
    survives n w := by
  induction n generalizing α with
  | zero => trivial
  | succ n ih =>
    rw [uncharged] at h
    rw [survives]
    intro a b
    exact ⟨closes_of_zero a b w (h a).1, ih _ ((h a).2 b)⟩

theorem winding_detection (w : Word α) (h : uncharged w.length w) :
    FreeGroup.mk w = 1 :=
  detection w (uncharged_survives w.length w h) le_rfl

end SquarePeg.PegScale.NodeWord
