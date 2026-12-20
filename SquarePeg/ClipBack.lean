import SquarePeg.ClipFamily

/-!
# Restoring the same real mark and reversing the choice of center
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Run Test Filter Topology Real

variable {γ : ℝ → ℂ} {a : Sectors γ} {x b u v : ℝ}

theorem back_ecc (h : Calibrated a) (b : ℝ) :
    eccentricity (backward γ) b = eccentricity γ (-b) := by
  have cf := h.cont.comp (continuous_id.neg : Continuous (fun t : ℝ => -t))
  have per : Function.Periodic (backward γ) 1 := (second_scan h).per
  refine le_antisymm (radius_le (fun t _ => ecc_upper h.cont h.periodic _ (-t))) (radius_le ?_)
  intro t _
  simpa [backward] using ecc_upper (γ := backward γ) cf per b (-t)

theorem back_first (γ : ℝ → ℂ) (x b : ℝ) :
    firstRadius (backward γ) x b = otherRadius γ (-x-1) (-b) := by
  unfold firstRadius otherRadius
  rw [← back_radius,radius_swap,sub_add_cancel]

theorem back_other (γ : ℝ → ℂ) (x b : ℝ) :
    otherRadius (backward γ) x b = firstRadius γ (-x-1) (-b) := by
  unfold firstRadius otherRadius
  rw [← back_radius,radius_swap,show -(x+1) = -x-1 by ring]

theorem back_split (h : Calibrated a) (f : Split (backward γ) x b u v) :
    Split γ (-x-1) (-b) (-v) (-u) := by
  obtain ⟨m,n,s,t⟩ := f
  rw [back_ecc h] at s t
  exact ⟨⟨by linarith [n.2],neg_lt_neg n.1⟩,
    ⟨neg_lt_neg m.2,by linarith [m.1]⟩,t,s⟩

def StrictBack (γ : ℝ → ℂ) (x a b : ℝ) : Prop :=
  ∀ N ∈ 𝓝 (x,b), ∃ u v, (u,v) ∈ N ∧ (u = x ∨ v = b) ∧
    u < a ∧ a < v ∧ v < u+1 ∧ firstRadius γ u a = firstRadius γ x a ∧
    otherRadius γ u a = otherRadius γ x a ∧
    √2 * dist (γ u) (γ a) < dist (γ v) (γ a)

theorem back_strict (h : Calibrated a) (s : StrictAt (backward γ) x u b) :
    StrictBack γ (-x-1) (-b) (-u) := by
  intro N n
  let f := fun z : Plane => (-z.1-1,-z.2)
  have cf : Continuous f := (continuous_fst.neg.sub continuous_const).prodMk continuous_snd.neg
  obtain ⟨l,t,m,e,a,r,w,y,k,d⟩ := s (f ⁻¹' N) ((cf.tendsto (x,u)) n)
  rw [back_first,back_first] at y
  rw [back_other,back_other] at k
  refine ⟨-l-1,-t,m,e.imp (congrArg (fun z => -z-1)) (congrArg Neg.neg),
    by linarith,neg_lt_neg r,by linarith,k,y,?_⟩
  rw [h.periodic.sub_eq]
  exact d

theorem back_mark (a : Sectors γ) (z : Plane) :
    -(opposite a z)-1 = origin a (rev z) := by
  unfold origin opposite
  rw [neg_neg]

end SquarePeg.SidePasting.Diagonal
