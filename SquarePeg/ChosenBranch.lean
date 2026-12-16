import SquarePeg.SupportBranches
import SquarePeg.ExteriorZeros
import SquarePeg.BranchOrder
import SquarePeg.HeightClip

/-! Select the branch that reaches a specified end of the opposite
gap using the sign of its transverse coordinate. -/

namespace SquarePeg.Support
open Set Spokes
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {rev : Bool}
  {n : Circle} {Q : ℂ} {C : I → ℂ} {W : ℝ}

theorem outward_injective (n : Circle) (Q : ℂ) : Function.Injective (outward n Q) :=
  fun _ _ h => sub_left_inj.mp ((div_left_inj' n.coe_ne_zero).mp h)

private theorem signed_order {A B : I → ℂ} (ca : Continuous A) (cb : Continuous B)
    (a0 : A 0 = 0) (b0 : B 0 = 0) (hw : 0 < W)
    (sa : ∀ s, -W ≤ (A s).re ∧ (A s).re ≤ 0)
    (sb : ∀ t, -W ≤ (B t).re ∧ (B t).re ≤ 0)
    (a1 : (A 1).re = -W) (b1 : (B 1).re = -W)
    {q : ℝ} (sep : q * (B 1).im < q * (A 1).im)
    (dis : ∀ s t, A s = B t → s = 0 ∧ t = 0) :
    ∀ s, (A s).re = -W → q * (B 1).im < q * (A s).im := by
  rcases le_total 0 q with pos|neg
  · have gt := lt_of_mul_lt_mul_left sep pos
    have cmp := branch_order ca cb a0 b0 hw sa sb a1 b1 gt dis
    have nz : q ≠ 0 := by intro e; simp [e] at sep
    exact fun s hs => mul_lt_mul_of_pos_left (cmp s hs) (lt_of_le_of_ne pos nz.symm)
  · have lt : (A 1).im < (B 1).im :=
      lt_of_not_ge fun h => not_le.mpr sep (mul_le_mul_of_nonpos_left h neg)
    have cmp := branch_order_lower cb ca b0 a0 hw sb sa b1 a1 lt
      (fun t s e => (dis _ _ e.symm).symm)
    have nz : q ≠ 0 := by intro e; simp [e] at sep
    exact fun s hs => mul_lt_mul_of_neg_left (cmp s hs) (lt_of_le_of_ne neg nz)

/-- A branch on the prescribed side for an interior equal-depth slice. -/
theorem Frame.branch_for (f : Frame γ ρ rev n Q C W) (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) {q : ℝ} (nz : q ≠ 0) :
    ∃ A : I → ℂ, Continuous A ∧ A 0 = Q ∧ depth n (A 1 - Q) = -W ∧
      (∀ s, A s ∈ range γ) ∧ (∀ t ∈ Ioo (0:I) 1, ∀ s, C t ≠ A s) ∧
      ∃ v ∈ Ioo (0:I) 1, ∀ s, depth n (A s - Q) = depth n (C v - Q) →
        q * (outward n Q (C v)).im < q * (outward n Q (A s)).im := by
  let R := outward n Q
  have cr : Continuous R := outward_cont n Q
  have hw : 0 < W := by linarith [f.left,f.width 0]
  have strip (z) (hz : z ∈ range γ) : -W ≤ (R z).re ∧ (R z).re ≤ 0 :=
    f.strip _ ((d.zero _).mpr hz).ge
  obtain ⟨A,B,ca,cb,a0,b0,ae,be,mem,dis,only⟩ := f.branches hγ inj
  have a1 : (R (A 1)).re = -W := by rw [ae]; exact f.left
  have b1 : (R (B 1)).re = -W := by rw [be]; exact f.right
  have zA : R (A 0) = 0 := by simp [a0,R,outward]
  have zB : R (B 0) = 0 := by simp [b0,R,outward]
  have sa := fun s => strip _ (mem s).1
  have sb := fun s => strip _ (mem s).2
  have uniq (s t) (e : R (A s) = R (B t)) := only s t (outward_injective n Q e)
  have ne : q * (R (A 1)).im ≠ q * (R (B 1)).im := by
    intro e
    have bad := uniq 1 1 (Complex.ext (a1.trans b1.symm) (mul_left_cancel₀ nz e))
    exact one_ne_zero bad.1
  rcases lt_or_gt_of_ne ne with lower|higher
  · refine ⟨B,cb,b0,b1,fun s => (mem s).2,fun t ht s => (dis t ht s).2,?_⟩
    have ord := signed_order (cr.comp cb) (cr.comp ca) zB zA hw sb sa b1 a1 lower
      (fun s t e => (uniq _ _ e.symm).symm)
    apply higher_at_interior (R ∘ C) (R ∘ B) (cr.comp f.cont) (cr.comp cb) q (e := 0)
    intro s hs
    simp only [Function.comp_apply,← ae] at hs ⊢
    exact ord s (hs.trans a1)
  · refine ⟨A,ca,a0,a1,fun s => (mem s).1,fun t ht s => (dis t ht s).1,?_⟩
    have ord := signed_order (cr.comp ca) (cr.comp cb) zA zB hw sa sb a1 b1 higher uniq
    apply higher_at_interior (R ∘ C) (R ∘ A) (cr.comp f.cont) (cr.comp ca) q (e := 1)
    intro s hs
    simp only [Function.comp_apply,← be] at hs ⊢
    exact ord s (hs.trans b1)

end SquarePeg.Support
