import SquarePeg.AcutePin

/-! Mixed contacts on three different rays based at the same pin.
The two radii are kept separate throughout. -/
noncomputable section
namespace SquarePeg.RadialPair
open AcutePin Exchange
open Complex (I)

variable {G : Set ℂ} {B n : ℂ} {r s t : ℝ}

def point (B n : ℂ) (r : ℝ) := B + (r : ℂ) * n

def Marks (G : Set ℂ) (B n : ℂ) (r s t : ℝ) : Prop :=
  B ∈ G ∧ point B n r ∈ G ∧ dia B (point B n s) ∈ G ∧ adj B (point B n t) ∈ G

def Distinct (B A D C : ℂ) : Prop :=
  B ≠ A ∧ B ≠ D ∧ B ≠ C ∧ A ≠ D ∧ A ≠ C ∧ D ≠ C

theorem off (hn : n ≠ 0) (hr : 0 < r) : point B n r ≠ B := by
  simpa only [point,ne_eq,add_eq_left] using
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hn

theorem distinct (hn : n ≠ 0) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    Distinct B (point B n r) (dia B (point B n s)) (adj B (point B n t)) := by
  have inj : Function.Injective (fun z : ℂ => B + z*n) := by
    intro x y e
    exact mul_right_cancel₀ hn (add_left_cancel e)
  have d : dia B (point B n s) = B + ((1-I)*s)*n := by unfold dia point; ring
  have a : adj B (point B n t) = B + (-I*t)*n := by unfold adj point; ring
  rw [d,a]
  have zero : B = B + (0:ℂ)*n := by simp
  unfold Distinct point
  refine ⟨(off hn hr).symm,?_,?_,?_,?_,?_⟩
  · intro e
    have h := congrArg Complex.re (inj (zero.symm.trans e))
    simp at h
    linarith
  · intro e
    have h := congrArg Complex.im (inj (zero.symm.trans e))
    simp at h
    linarith
  · intro e
    have h := congrArg Complex.im (inj e)
    simp at h
    linarith
  · intro e
    have h := congrArg Complex.re (inj e)
    simp at h
    linarith
  intro e
  have h := congrArg Complex.re (inj e)
  simp at h
  linarith

/-- The two positive radii may give eight distributions of contacts.
The two constant distributions already give squares. -/
def Split (G : Set ℂ) (B n : ℂ) (r s : ℝ) : Prop :=
  Marks G B n s r r ∨ Marks G B n r s r ∨ Marks G B n r r s

theorem same (hn : n ≠ 0) (hr : 0 < r) (h : Marks G B n r r r) :
    HasCenteredSquare G :=
  square h.1 h.2.1 h.2.2.1 h.2.2.2 (off hn hr)

theorem choose_marks (hb : B ∈ G) (hn : n ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (a : point B n r ∈ G ∨ point B n s ∈ G)
    (d : dia B (point B n r) ∈ G ∨ dia B (point B n s) ∈ G)
    (c : adj B (point B n r) ∈ G ∨ adj B (point B n s) ∈ G)
    (miss : ¬ HasCenteredSquare G) :
    r ≠ s ∧ (Split G B n r s ∨ Split G B n s r) := by
  constructor
  · rintro rfl
    exact miss (same hn hr ⟨hb,a.elim id id,d.elim id id,c.elim id id⟩)
  rcases a with a|a <;> rcases d with d|d <;> rcases c with c|c
  · exact False.elim (miss (same hn hr ⟨hb,a,d,c⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨hb,a,d,c⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hb,a,d,c⟩))
  · exact Or.inr (Or.inl ⟨hb,a,d,c⟩)
  · exact Or.inl (Or.inl ⟨hb,a,d,c⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hb,a,d,c⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hb,a,d,c⟩))
  exact False.elim (miss (same hn hs ⟨hb,a,d,c⟩))

theorem active {x y : ℝ} (h : min x y = 0) :
    0 ≤ x ∧ 0 ≤ y ∧ (x = 0 ∨ y = 0) := by
  have m := le_min_iff.mp h.ge
  exact ⟨m.1,m.2,(min_choice x y).imp (fun e => e.symm.trans h) (fun e => e.symm.trans h)⟩

def Signs (ρ : ℂ → ℝ) (B P : ℂ) : Prop :=
  ρ P ≤ 0 ∧ ρ (dia B P) ≤ 0 ∧ 0 ≤ ρ (adj B P)

/-- Both radii use the same three predictions. Positive rescaling
of each separate row does not affect a zero of its minimum. -/
theorem mixed {ρ : ℂ → ℝ} (zero : ∀ p, ρ p = 0 ↔ p ∈ G)
    (hb : B ∈ G) (hn : n ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (a : min (-ρ (point B n r)) (-ρ (point B n s)) = 0)
    (d : min (-ρ (dia B (point B n r))) (-ρ (dia B (point B n s))) = 0)
    (c : min (ρ (adj B (point B n r))) (ρ (adj B (point B n s))) = 0)
    (miss : ¬ HasCenteredSquare G) :
    Signs ρ B (point B n r) ∧ Signs ρ B (point B n s) ∧
      r ≠ s ∧ (Split G B n r s ∨ Split G B n s r) := by
  obtain ⟨ar,as',az⟩ := active a
  obtain ⟨dr,ds,dz⟩ := active d
  obtain ⟨cr,cs,cz⟩ := active c
  refine ⟨⟨neg_nonneg.mp ar,neg_nonneg.mp dr,cr⟩,
    ⟨neg_nonneg.mp as',neg_nonneg.mp ds,cs⟩,
    choose_marks hb hn hr hs ?_ ?_ ?_ miss⟩
  · simpa only [neg_eq_zero,zero] using az
  · simpa only [neg_eq_zero,zero] using dz
  simpa only [zero] using cz

/-- Homotopy from endpoint minima to a constant positive ray.
Any zero stays in the weakly positive region at the first point. -/
def row (u x y a : ℝ) := (1-u)*min x y + u*(x-a)

theorem nonnegative {u x y a : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a)
    (e : row u x y a = 0) : 0 ≤ x := by
  unfold row at e
  nlinarith only [e,mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr hu.2),
    mul_nonneg hu.1 ha]

theorem terminal {u x y a : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (h : x < a) (n : y < 0) :
    row u x y a < 0 := by
  unfold row
  rcases hu.1.eq_or_lt with e|e
  · rw [← e]
    simpa using (min_lt_of_right_lt n : min x y < 0)
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2) ((min_le_right x y).trans n.le))
    (mul_neg_of_pos_of_neg e (sub_neg.mpr h))

end SquarePeg.RadialPair
end
