import SquarePeg.ArcReturnPairedBand

/-! A switch has a clearance from the exterior base. Two switch types
are incompatible with the third at the same exterior triangle. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {U V A B : ℂ}

theorem switch_far (s : Opposed ρ U V A B) (d : SharesBoth U V A B) :
    ‖B-A‖ ≤ ‖fourth U V - A‖ ∧ ‖B-A‖ ≤ ‖fourth U V - B‖ := by
  have k (z : ℂ) (h : 1 ≤ |z.re| ∨ 1 ≤ |z.im|) :
      ‖B-A‖ ≤ ‖z*(B-A)‖ := by
    rw [norm_mul]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact h.elim (fun a => a.trans (Complex.abs_re_le_norm _))
      (fun b => b.trans (Complex.abs_im_le_norm _))
  have e (z : ℂ) (p : fourth U V-A = z*(B-A)) (h : 1 ≤ |z.re| ∨ 1 ≤ |z.im|)
      (l : 1 ≤ |(z-1).re| ∨ 1 ≤ |(z-1).im|) :
      ‖B-A‖ ≤ ‖fourth U V - A‖ ∧ ‖B-A‖ ≤ ‖fourth U V - B‖ := by
    rw [show fourth U V - B = (z-1)*(B-A) by linear_combination p,p]
    exact ⟨k _ h,k _ l⟩
  rcases switch_location s d with p|p|p|p
  · apply e _ p <;> norm_num
  · apply e _ p <;> norm_num
  · apply e (-1) (by rw [p, neg_one_mul]) <;> norm_num
  apply e _ p <;> norm_num

theorem switch_conflict (s : Opposed ρ B (third A B) A B) :
    ¬ Opposed ρ A (third A B) A B ∧ ¬ Opposed ρ B A A B := by
  have u : third A (third A B) = fourth B (third A B) := by
    unfold third fourth; ring
  have v : fourth B A = third B (third A B) := by
    unfold third fourth
    linear_combination (A-B)*Complex.I_mul_I
  constructor
  · intro w
    have k := w.2.2.1
    rw [u] at k
    exact s.2.2.2.1.ne k.symm
  intro w
  have k := w.2.2.2.1
  rw [v,s.2.2.1] at k
  exact lt_irrefl _ k

/-- A strict approach to either exterior base endpoint prevents any
change of the matching role throughout a connected family. -/
theorem lock_near (c : Continuous γ) {K : Set DualData} (n : IsPreconnected K)
    {dir : Bool} (m : ∀ p ∈ K, Paired γ ρ dir p)
    (near : ∀ p ∈ K, let Q := fourth (innerU γ p) (innerV γ p)
                     let A := outerA γ p
                     let B := outerB γ p
                     min ‖Q-A‖ ‖Q-B‖ < ‖B-A‖) :
    Locked K (innerU γ) (innerV γ) (outerA γ) (outerB γ) := by
  rcases band_switch_or_lock c n m with ⟨p,h,d⟩|e
  · have w := switch_far (m p h).1 d
    exact (not_lt_of_ge (le_min w.1 w.2) (near p h)).elim
  exact e

end SquarePeg.ArcReturn
