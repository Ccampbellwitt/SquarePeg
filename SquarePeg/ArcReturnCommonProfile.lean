import SquarePeg.ArcReturnAtScale

/-! The two arms may oscillate infinitely often. A single function of
distance that registers each strict height increase suffices. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b : Bool}

def CommonProfile (γ : Circle → ℂ) (b : Bool) :=
  ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ ContinuousOn f (Icc 0 r) ∧
    (∀ x ∈ Icc (0:ℝ) r, f 0 ≤ f x) ∧
    ∀ (j : Bool) (l w : Circle), 0 < side b j l → 0 < side b j w →
      sizeAt b (γ l) < r → sizeAt b (γ w) < r →
      |(γ l).im| < |(γ w).im| → f (run b (γ l)) < f (run b (γ w))

theorem positive_max {a : ℝ} (ap : 0 < a) {f : ℝ → ℝ}
    (cf : ContinuousOn f (Icc 0 a)) (base : f 0 ≤ f a) :
    ∃ t : ℝ, 0 < t ∧ t ≤ a ∧ ∀ u ∈ Icc 0 t, f u ≤ f t := by
  obtain ⟨t,ht,maxi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ap.le) cf
  rcases ht.1.eq_or_lt with e|p
  · subst t
    exact ⟨a,ap,le_rfl,fun u hu => (maxi hu).trans base⟩
  exact ⟨t,p,ht.2,fun u hu => maxi ⟨hu.1,hu.2.trans ht.2⟩⟩

theorem CommonProfile.clear (h : CommonProfile γ b) (s : SplitSlab γ) :
    ClearScales γ b := by
  obtain ⟨r,f,rp,cf,lo,sg⟩ := h
  intro δ dp
  let a := min r δ / 2
  have ap : 0 < a := half_pos (lt_min rp dp)
  have small : a < min r δ := half_lt_self (lt_min rp dp)
  have ar := small.trans_le (min_le_left _ _)
  obtain ⟨t,tp,ta,best⟩ := positive_max ap
    (cf.mono (Icc_subset_Icc le_rfl ar.le)) (lo a ⟨ap.le,ar.le⟩)
  refine ⟨t,tp,ta.trans_lt (small.trans_le (min_le_right _ _)),?_⟩
  rintro ⟨j,l,w,sl,sw,e,u,v,x⟩
  have tr := ta.trans_lt ar
  have wt : run b (γ w) < t := by linarith [abs_nonneg (γ l).im]
  have lsmall : sizeAt b (γ l) < r := max_lt (e.trans_lt tr) ((v.trans x).trans tr)
  have wsmall : sizeAt b (γ w) < r := max_lt (wt.trans tr) (x.trans tr)
  have a1 := sg j l w sl sw lsmall wsmall v
  rw [e] at a1
  exact (not_le.mpr a1) (best _ ⟨run_nonneg s b w,wt.le⟩)

theorem square_of_common_profiles (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ)
    (left : EndCondition γ true ∨ CommonProfile γ true)
    (right : EndCondition γ false ∨ CommonProfile γ false) :
    Exchange.HasCenteredSquare (range γ) :=
  square_of_split_scales c inj cr pos bd wrap s
    (left.imp_right (fun h => h.clear s)) (right.imp_right (fun h => h.clear s))
end SquarePeg.ArcReturn
