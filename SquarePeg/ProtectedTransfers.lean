import SquarePeg.ComponentPassage
import SquarePeg.SignedTransfers

/-! Main theorem. The two third contacts are joined through a fixed component
of simultaneous strict readings. There is a uniform bound for the number of
rectangular moves to the balanced points of all selected passages. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange Slanted
open scoped unitInterval

theorem avoid_closure {z : Circle} (h : ∀ s ∈ Icc 0 (π/2), z ≠ Circle.exp s) :
    z ∉ closure sector := by
  have inc : sector ⊆ Circle.exp '' Icc 0 (π/2) :=
    fun a ha => ⟨_,Ioo_subset_Icc_self (angles ha),Circle.exp_arg _⟩
  intro hz
  obtain ⟨s,hs,e⟩ := closure_minimal inc
    (isCompact_Icc.image Circle.exp.continuous).isClosed hz
  exact h s hs e.symm

theorem protected_passages {γ : Circle → ℂ} {ρ : ℂ → ℝ}
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ (x : Pair) (k₀ ε r : ℝ) (n : ℕ), x ∈ inside γ ρ ∧
      Essential ∅ (halfTest (marked γ ρ x)) ∧ k₀ < 0 ∧ 0 < ε ∧ 0 < r ∧
      ∀ k ≤ k₀, ∃ (f : I → Position) (u v a t b : I), Gap k γ f u v ∧
        Changes (readPhase (marked γ ρ x) ∘ f) u v ∧
        (∀ s ∈ Icc u v, ε ≤ lengthAt γ (f s).2) ∧
        u < a ∧ a < t ∧ t < b ∧ b < v ∧
        ((FirstOn γ ρ (f a) ∧ SecondOn γ ρ (f b)) ∨
         (SecondOn γ ρ (f a) ∧ FirstOn γ ρ (f b))) ∧
        (∀ w ∈ Ioo a b, (f w).2 ∈ pathComponentIn x (inside γ ρ)) ∧
        direction γ ρ (f t).2 = Circle.exp (π/4) ∧
        (f t).2 ∈ reach (inside γ ρ ∩ {z | r < margin γ ρ z}) x n := by
  obtain ⟨x,hx,em⟩ := mark_essential d cg inj miss ess
  obtain ⟨k₀,ε,neg,ep,scale⟩ := uniform_gap_scale cg inj
  obtain ⟨r,n,rp,bridge⟩ := finite_component_transfers d cg inj miss x ep
  refine ⟨x,k₀,ε,r,n,hx,em,neg,ep,rp,?_⟩
  intro k hk
  obtain ⟨sep,sc⟩ := scale k hk
  obtain ⟨f,u,v,_,g,_,j,_⟩ := tilted_hit d cg inj miss em sep
  have fd (s) : (f s).2 ∈ distinct := (g.motion.2.2.1 s).1
  obtain ⟨a,b,t,ua,at',tb,bv,h,inside',hit⟩ :=
    localized_passage (x := x) (f := fun t => (f t).2) g.motion.1.snd fd d cg inj miss
      g.lt.le (avoid_closure (avoid sep d g.left)) (avoid_closure (avoid sep d g.right)) j
  have pos (w) := norm_pos_iff.mpr (d.nonzero miss inj (g.motion.2.2.1 w).1)
  have data (w) (s : ℝ) (e : direction γ ρ (f w).2 = Circle.exp s) :=
    phase_coords (x := (f w).2.1) (y := (f w).2.2) (γ := γ) (ρ := ρ) e
  have left (w) (e : direction γ ρ (f w).2 = Circle.exp (π/2)) : FirstOn γ ρ (f w) := by
    obtain ⟨l,q⟩ := data w _ e
    unfold FirstOn
    simpa [l,q] using pos w
  have right (w) (e : direction γ ρ (f w).2 = Circle.exp 0) : SecondOn γ ρ (f w) := by
    obtain ⟨l,q⟩ := data w _ e
    unfold SecondOn
    simpa [l,q] using pos w
  refine ⟨f,u,v,a,t,b,g,j,sc g,ua,at',tb,bv,?_,inside',
    (marked_hit (p := (f t).2) hit).2,bridge _ (sc g t
      ⟨(ua.trans at').le,(tb.trans bv).le⟩) hit⟩
  rcases h with h|h
  · exact .inr ⟨right a h.1,left b h.2⟩
  · exact .inl ⟨left a h.1,right b h.2⟩

end SquarePeg.Quadrant
