import SquarePeg.SlantedSweep

/-! A whole half-line of support tilts works for any Jordan parametrization. -/

noncomputable section
namespace SquarePeg.Slanted
open Set Support

variable {γ : Circle → ℂ}

/-- A uniform lower bound for the horizontal separation at every pair of
support contacts, valid for all sufficiently negative tilts. It need not hold
between the contacts while a mark traverses a recessed arc. -/
theorem uniform_separation (hγ : Continuous γ) (inj : Function.Injective γ) :
    ∃ k₀ δ : ℝ, k₀ < 0 ∧ 0 < δ ∧ ∀ k ≤ k₀, ∀ p ∈ pairs k γ,
      δ < depth p.1 (γ p.2.2) - depth p.1 (γ p.2.1) := by
  let w := fun p : Position => depth p.1 (γ p.2.2) - depth p.1 (γ p.2.1)
  have cw : Continuous w :=
    (depth_cont.comp (continuous_fst.prodMk (hγ.comp continuous_snd.snd))).sub
      (depth_cont.comp (continuous_fst.prodMk (hγ.comp continuous_snd.fst)))
  obtain ⟨a,ha,_⟩ := has_pivot hγ 1
  obtain ⟨q,hq,least⟩ := (compact_pivots hγ).exists_isMinOn ⟨a,ha⟩ cw.continuousOn
  have wq : 0 < w q := sub_pos.mpr (width_pos hγ inj hq)
  let δ := w q / 2
  have pos : 0 < δ := half_pos wq
  let h := fun p : Position =>
    |(γ p.2.1 / (p.1 : ℂ)).im - (γ p.2.2 / (p.1 : ℂ)).im|
  have ch : Continuous h := by
    have c := continuous_coe (continuous_fst (X := Circle) (Y := Circle × Circle))
    exact ((Complex.continuous_im.comp ((hγ.comp continuous_snd.fst).div c
      (fun p => p.1.coe_ne_zero))).sub (Complex.continuous_im.comp
        ((hγ.comp continuous_snd.snd).div c (fun p => p.1.coe_ne_zero)))).abs
  obtain ⟨r,_,greatest⟩ := isCompact_univ.exists_isMaxOn univ_nonempty ch.continuousOn
  have hr : 0 ≤ h r := abs_nonneg _
  have neg : -(h r + 1) / δ < 0 := div_neg_of_neg_of_pos (by linarith) pos
  refine ⟨_,δ,neg,pos,?_⟩
  intro k hk p hp
  have cp : Continuous (fun v => depth p.1 (γ v)) := depth_cont.comp (continuous_const.prodMk hγ)
  obtain ⟨b,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty cp.continuousOn
  have pp : (p.1,b,p.2.2) ∈ Pivots γ := fun v => ⟨lo (mem_univ v),(hp v).2⟩
  have lower : 2 * δ ≤ depth p.1 (γ p.2.2) - depth p.1 (γ b) := by
    rw [show 2 * δ = w q by unfold δ; ring]
    exact least pp
  have height : (γ p.2.1 / (p.1 : ℂ)).im - (γ b / (p.1 : ℂ)).im ≤ h r :=
    (le_abs_self _).trans (greatest (mem_univ (p.1,p.2.1,b)))
  have front := (hp b).1
  unfold back at front
  by_contra! bad
  have rise : δ ≤ depth p.1 (γ p.2.1) - depth p.1 (γ b) := by linarith only [lower,bad]
  have fall := mul_le_mul_of_nonpos_left rise (hk.trans neg.le)
  linarith only [fall,(le_div_iff₀ pos).mp hk,height,front]

/-- Distinct support contacts at all sufficiently negative tilts. -/
theorem eventually_separate (hγ : Continuous γ) (inj : Function.Injective γ) :
    ∃ k₀ : ℝ, ∀ k ≤ k₀, Separate k γ := by
  obtain ⟨k₀,δ,_,pos,gap⟩ := uniform_separation hγ inj
  refine ⟨k₀,fun k hk p hp e => ?_⟩
  have h := gap k hk p hp
  rw [e,sub_self] at h
  exact (pos.trans h).false

end SquarePeg.Slanted
