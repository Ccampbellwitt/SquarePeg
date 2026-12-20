import SquarePeg.MirrorSheets

/-! Every admissible glide gives an open-arc intersection. -/
noncomputable section
namespace SquarePeg.Mirror.Sheets
open Real Set
open scoped ComplexConjugate unitInterval

variable {T : Loop} {n : ℤ} {a : ℝ} (d : Sheets T n a)

include d
private theorem ends (j : ℝ) (k : ℤ) (e : (k:ℝ) = -n - j) (p : k ≠ 0) :
    glide j (T.U 1) ∉ T.trace ∧ glide (-j) (T.U 0) ∉ T.trace ∧
    T.total (glide j (T.U 1)) = 0 ∧ T.total (glide (-j) (T.U 0)) = 0 ∧
    around T.U (glide j (T.U 1)) + around T.U (glide (-j) (T.U 0)) = 0 := by
  have e₁ : glide j (T.U 1) = T.U 0 + ((-k:ℤ):ℝ) := by
    rw [Int.cast_neg,e,d.left,d.right,glide]
    simp
    ring
  have e₂ : glide (-j) (T.U 0) = T.U 1 + (k:ℝ) := by
    rw [e,d.left,d.right,glide]
    simp
    ring
  have r := neg_ne_zero.mpr p
  rw [e₁,e₂]
  refine ⟨d.deck _ r _ (T.u 0),d.deck _ p _ (T.u 1),
    (d.deck _ r).vanish (by exact_mod_cast r) _ (T.u 0),
    (d.deck _ p).vanish (by exact_mod_cast p) _ (T.u 1),?_⟩
  rw [Int.cast_neg,Complex.ofReal_neg,← sub_eq_add_neg]
  exact (d.deck _ p).diagonal

theorem horizontal (j : ℤ) (s : j^2 < n^2) (h : a ≠ 0) :
    T.Meets (glide (j:ℝ)) := by
  have d₁ : -n-j ≠ 0 := by
    intro l
    have e : j = -n := by omega
    rw [e,neg_sq] at s
    exact lt_irrefl _ s
  have d₂ : -n+j ≠ 0 := by
    intro l
    have e : j = n := by omega
    rw [e] at s
    exact lt_irrefl _ s
  obtain ⟨p,q,_,y,b⟩ := d.ends j _ (by push_cast; ring) d₁
  have u := d.ends (-(j:ℝ)) _ (by push_cast; ring) d₂
  rw [neg_neg] at u
  obtain ⟨r,w,z,_,c⟩ := u
  by_contra no
  have e := T.test (rev_glide _) p w r q (z.trans y.symm) no
  apply T.not_cancel p r _ _ (by linarith)
  · rw [d.right]
    simp [glide]
    nlinarith [sq_pos_of_ne_zero h,sq_nonneg (j:ℝ)]
  rw [d.right,d.left]
  simp [glide]
  have m : (j:ℝ)^2 < (n:ℝ)^2 := by exact_mod_cast s
  nlinarith

end SquarePeg.Mirror.Sheets
