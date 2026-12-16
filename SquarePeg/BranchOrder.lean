import SquarePeg.HalfPlaneCrossing

/-! ## Ordering support contacts on the two branches of a strip -/
namespace SquarePeg.Spokes

open scoped unitInterval ComplexConjugate

variable {A B : I → ℂ} {W : ℝ}

theorem branch_order (ca : Continuous A) (cb : Continuous B)
    (a0 : A 0 = 0) (b0 : B 0 = 0) (hw : 0 < W)
    (sa : ∀ s, -W ≤ (A s).re ∧ (A s).re ≤ 0)
    (sb : ∀ t, -W ≤ (B t).re ∧ (B t).re ≤ 0)
    (a1 : (A 1).re = -W) (b1 : (B 1).re = -W)
    (sep : (B 1).im < (A 1).im)
    (dis : ∀ s t, A s = B t → s = 0 ∧ t = 0) :
    ∀ s, (A s).re = -W → (B 1).im < (A s).im := by
  intro s hs
  have sn : s ≠ 0 := by
    intro e
    rw [e,a0,Complex.zero_re] at hs
    linarith
  by_contra! h
  have low : (A s).im < (B 1).im := h.lt_of_ne fun he =>
    sn (dis s 1 (Complex.ext (hs.trans b1.symm) he)).1
  let v := fun p : I × I => A (max s p.1) - B (σ p.2)
  have cv : Continuous v := by unfold v; fun_prop
  have start (x : I) : 0 ≤ (v (x,0)).re := by
    simp [v,b1]; linarith [(sa (max s x)).1]
  have finish (x : I) : (v (x,1)).re ≤ 0 := by
    simpa [v,b0] using (sa (max s x)).2
  have ar (t : I) : (v (1,t)).re ≤ 0 := by
    simpa [v,a1, max_eq_right (show s ≤ (1:I) from le_top)] using (sb (σ t)).1
  have br (t : I) : (v (s,t)).re ≤ 0 := by
    simpa [v,hs] using (sb (σ t)).1
  have ai : 0 < (v (1,0)).im := by
    simpa [v,max_eq_right (show s ≤ (1:I) from le_top)] using sep
  have bi : (v (s,0)).im < 0 := by simpa [v] using low
  obtain ⟨x,t,e⟩ := HalfPlaneCrossing.moving_zero cv start finish ar ai br bi
  have k := (dis _ _ (sub_eq_zero.mp e)).1
  exact sn (le_antisymm ((le_max_left s x).trans_eq k) bot_le)

theorem branch_order_lower (ca : Continuous A) (cb : Continuous B)
    (a0 : A 0 = 0) (b0 : B 0 = 0) (hw : 0 < W)
    (sa : ∀ s, -W ≤ (A s).re ∧ (A s).re ≤ 0)
    (sb : ∀ t, -W ≤ (B t).re ∧ (B t).re ≤ 0)
    (a1 : (A 1).re = -W) (b1 : (B 1).re = -W)
    (sep : (B 1).im < (A 1).im)
    (dis : ∀ s t, A s = B t → s = 0 ∧ t = 0) :
    ∀ t, (B t).re = -W → (B t).im < (A 1).im := by
  have k := branch_order (A := fun t => conj (B t)) (B := fun t => conj (A t))
    (Complex.continuous_conj.comp cb) (Complex.continuous_conj.comp ca) (by simp [b0]) (by simp [a0]) hw sb sa b1 a1
    (by simpa using sep) (fun s t e => (dis t s (by simpa using congrArg (starRingEnd ℂ) e.symm)).symm)
  simpa using k

end SquarePeg.Spokes
