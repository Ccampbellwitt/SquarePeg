import SquarePeg.HullSpan

/-!
# One exceptional physical point cannot support the whole arc

The parameter tests may miss A and A-1. Those exceptions represent
the same point even if the family wraps around the period.
-/

noncomputable section
namespace SquarePeg.Hull
open Set

variable {m A M : ℝ} {γ : ℝ → ℂ}

private theorem common_height (X Y : ℂ) :
    ∃ n : ℂ, n ≠ 0 ∧ proj n X = proj n Y := by
  rcases eq_or_ne X Y with e | e
  · exact ⟨1,one_ne_zero,by rw [e]⟩
  refine ⟨⟨X.im-Y.im,Y.re-X.re⟩,?_,?_⟩
  · intro h
    have a : X.im - Y.im = 0 := congrArg Complex.re h
    have b : Y.re - X.re = 0 := congrArg Complex.im h
    exact e (Complex.ext (sub_eq_zero.mp b).symm (sub_eq_zero.mp a))
  · simp only [proj]
    ring

private theorem long_bound (c : Continuous γ) (per : ∀ t, γ (t-1) = γ t)
    (span : 1 ≤ M-m) (n : ℂ) (pn : n ≠ 0)
    (level : proj n (γ m) = proj n (γ A))
    (inside : ∀ z ∈ Ioo m M, γ z ≠ γ A → Behind γ (Icc m M) (γ z))
    (w : ℝ) (hw : w ∈ Icc m M) : proj n (γ w) ≤ proj n (γ A) := by
  obtain ⟨x,hx,e⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show m ≤ M by
    linarith)) (proj_cont n c).continuousOn
  have high (t : ℝ) (ht : t ∈ Icc m M) : proj n (γ t) ≤ proj n (γ x) := e ht
  apply (high w hw).trans
  have test (z : ℝ) (hz : z ∈ Icc m M) (eq : γ z = γ x) (lt : z < M) :
      proj n (γ x) ≤ proj n (γ A) := by
    rcases hz.1.eq_or_lt with e | e
    · rw [← eq,← e,level]
    rcases eq_or_ne (γ z) (γ A) with same|ne
    · rw [← eq,same]
    obtain ⟨t,ht,h⟩ := inside z ⟨e,lt⟩ ne n pn
    rw [eq] at h
    exact False.elim (not_le_of_gt h (high t ht))
  rcases hx.2.eq_or_lt with h|h
  · exact test (x-1) ⟨by linarith, by linarith⟩ (per x) (by linarith)
  exact test x hx rfl h

theorem full_turn (c : Continuous γ) (per : ∀ t, γ (t-1) = γ t)
    (span : 1 ≤ M-m)
    (inside : ∀ z ∈ Ioo m M, z ≠ A → z ≠ A-1 → Behind γ (Icc m M) (γ z)) :
    False := by
  have inner (z : ℝ) (hz : z ∈ Ioo m M) (ne : γ z ≠ γ A) : Behind γ (Icc m M) (γ z) :=
    inside z hz (fun e => ne (congrArg γ e)) (fun e => ne (by rw [e,per A]))
  obtain ⟨n,pn,lev⟩ := common_height (γ m) (γ A)
  have neg (z : ℂ) : proj (-n) z = - proj n z := by
    simp only [proj,Complex.neg_re,Complex.neg_im]
    ring
  have eq (z : ℝ) (hz : z ∈ Icc m M) : proj n (γ z) = proj n (γ A) := by
    apply le_antisymm (long_bound c per span n pn lev inner z hz)
    have h := long_bound c per span (-n) (neg_ne_zero.mpr pn)
      (by rw [neg,neg,lev]) inner z hz
    simpa only [neg,neg_le_neg_iff] using h
  obtain ⟨x,hx,ea,eb⟩ : ∃ x ∈ Ioo m M, x ≠ A ∧ x ≠ A-1 := by
    by_cases a : m + 1/2 = A
    · exact ⟨m+1/4,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    by_cases b : m + 1/2 = A-1
    · exact ⟨m+1/4,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    exact ⟨m+1/2,⟨by linarith,by linarith⟩,a,b⟩
  obtain ⟨t,ht,h⟩ := inside x hx ea eb n pn
  rw [eq x ⟨hx.1.le,hx.2.le⟩,eq t ht] at h
  exact lt_irrefl _ h

/-- This is the last step in the single-end hull argument.
The initial and final subarcs must furnish strict improvements
in every direction. There is no test at the collapsing point. -/
theorem incompatible (c : Continuous γ) (per : ∀ t, γ (t-1) = γ t)
    (inj : M-m < 1 → InjOn γ (Icc m M))
    (span : m < M) (cut : A ∈ Icc m M)
    (before : ∀ z ∈ Ioo m A, z ≠ A-1 → Behind γ (Icc z M) (γ z))
    (after : ∀ z ∈ Ioo A M, Behind γ (Icc m z) (γ z)) : False := by
  rcases lt_or_ge (M-m) 1 with h|h
  · exact short_span c (inj h) span cut (fun z hz => before z hz (by
      linarith [hz.1,cut.2])) after
  refine full_turn (A := A) c per h ?_
  intro z hz ne ne'
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (before z ⟨hz.1,lt⟩ ne').mono (Icc_subset_Icc hz.1.le le_rfl)
  exact (after z ⟨gt,hz.2⟩).mono (Icc_subset_Icc le_rfl hz.2.le)

end SquarePeg.Hull
