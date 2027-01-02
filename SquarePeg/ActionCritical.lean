import SquarePeg.ActionOrder

/-!
# Spectrality of the selected level

A failed surjection is forced across every sufficiently small open
window around the same level. An action with a contact-free open
neighborhood cannot be selected.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set
universe u v

variable {I : Type v} {F : Sweep.{u} I}
variable (D : Detector F) (i : I) {a b : ℝ}

theorem Detector.window : D.start + 3 * D.width / 4 ≤ D.level i ∧
    D.level i ≤ D.top + D.width / 4 := by
  constructor <;> linarith [D.near i,D.back i,D.lower i,D.upper i]

theorem Detector.closer (ha : D.start + F.cost i D.center ≤ a)
    (hl : a < D.level i) : a ∈ D.active i := by
  obtain ⟨s,⟨h,x,k⟩,l⟩ := exists_lt_of_lt_csSup (D.exists_active i) hl
  have t : a + F.cost i i ≤ s := by simpa [F.diag] using l.le
  refine ⟨ha,F.move t x,?_⟩
  rw [F.chain t ha h]
  exact k

theorem Detector.jump (ha : D.start + F.cost i D.center ≤ a)
    (hl : a < D.level i) (hh : D.level i < b) :
    ¬ Function.Surjective ((F.sys i).down (hl.trans hh).le) := by
  intro full
  obtain ⟨q,y,k⟩ := D.closer i ha hl
  obtain ⟨x,e⟩ := full y
  have h : D.start + F.cost i D.center ≤ b := q.trans (hl.trans hh).le
  have p : a + F.cost i i ≤ b := by simpa [F.diag] using (hl.trans hh).le
  have f : b ∈ D.active i := by
    refine ⟨h,x,?_⟩
    rw [← F.chain p q h,F.same p (hl.trans hh).le,e]
    exact k
  exact (not_le_of_gt hh) (le_csSup (D.bound i) f)

/-- Local constancy off the contact set is sufficient. -/
theorem Detector.critical (C : ℝ → Prop)
    (clear : ∀ s, ¬ C s → ∃ ε : ℝ, 0 < ε ∧
      ∀ a b, s - ε < a → b < s + ε → ∀ h : a ≤ b,
        Function.Surjective ((F.sys i).down h)) : C (D.level i) := by
  by_contra n
  obtain ⟨ε,p,g⟩ := clear _ n
  let d := min (ε/2) (D.width/4)
  have hd : 0 < d := lt_min (by linarith) (by linarith [D.pos])
  have de : d ≤ ε/2 := min_le_left _ _
  have dw : d ≤ D.width/4 := min_le_right _ _
  have ha : D.start + F.cost i D.center ≤ D.level i - d :=
    by linarith [(D.window i).1,D.pos,D.back i]
  exact D.jump i ha (by linarith) (show D.level i < D.level i + d by linarith)
    (g _ _ (by linarith) (by linarith) _)

end SquarePeg.PegScale
