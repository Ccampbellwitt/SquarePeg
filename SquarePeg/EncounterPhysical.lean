import SquarePeg.EncounterTraversal

/-!
# Returning the two hits to the original curve

Each missing point is expressed in physical coordinates using the
same actual right vertex. Neither selected mark can be an endpoint.
-/
noncomputable section
namespace SquarePeg.Encounter
open Set Real

private theorem transport {A D X U V : ℂ} (a : A ≠ 0)
    (h : Inside U V ((X-D)/A)) :
    Inside (D+U*A) (D+V*A) X := by
  obtain ⟨t,ht,e⟩ := h
  refine ⟨t,ht,?_⟩
  rw [sub_eq_iff_eq_add.mp ((div_eq_iff a).mp e)]
  ring

namespace Frame
variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} (F : Frame Γ K)
    {H : Set (ℝ × ℝ)}

/-- Physical missing corner, given the parameter of either first acute mark. -/
def missing (p : ↥F.live × unitInterval) (r : ℝ) :=
  Γ (F.d p.1) + P*(Γ r - Γ (F.d p.1))

theorem predicted {p : ↥F.live × unitInterval} {r s : ℝ}
    (e : Γ s - Γ (F.d p.1) = Complex.I * (Γ r - Γ (F.d p.1))) :
    F.missing p r = Γ r + Γ s - Γ (F.d p.1) := by
  unfold missing P
  linear_combination -e

theorem normal_second (p : ↥F.live × unitInterval) :
    F.missing p (F.mark p) =
      Γ (F.d p.1) + P*F.R p*(Γ (F.b p.1) - Γ (F.d p.1)) := by
  rw [mul_assoc,R,shape,div_mul_cancel₀ _ (F.nonzero p.1.property)]
  rfl

def TwoMarks (p : ↥F.live × unitInterval) :=
  ∃ u ∈ Ioo (F.mark p) (F.c p.1), ∃ v ∈ Ioo (F.c p.1) (F.mark p + 1),
    Γ u ≠ Γ v ∧ Inside (F.missing p (F.b p.1)) (F.missing p (F.mark p)) (Γ u) ∧
      Inside (F.missing p (F.b p.1)) (F.missing p (F.mark p)) (Γ v)

theorem original {p : ↥F.live × unitInterval}
    (h : SegmentPair (F.shape p) (F.mark p) (F.c p.1) (F.R p)) : F.TwoMarks p := by
  obtain ⟨u,hu,v,hv,iu,iv⟩ := h
  refine ⟨u,hu,v,hv,F.distinct (hu.2.trans hv.1) (by linarith [hu.1,hv.2]),?_⟩
  rw [F.normal_second]
  exact ⟨transport (F.nonzero p.1.property) iu,transport (F.nonzero p.1.property) iv⟩

theorem leg_eq (p : ↥F.live × unitInterval) :
    ‖F.R p‖ = dist (Γ (F.mark p)) (Γ (F.d p.1)) / dist (Γ (F.b p.1)) (Γ (F.d p.1)) := by
  rw [R,shape,norm_div,dist_eq_norm,dist_eq_norm]

theorem both_miss (d : F.Calibrated H) (x : F.upper H) (s : ℝ) :
    Γ s ≠ F.missing x (F.first x) ∧ Γ s ≠ F.missing x (F.middleR x) := by
  have h (q : ℂ) (k : q ≠ 0)
      (e : Γ s = Γ (F.d x.val.1) + q*(Γ (F.first x) - Γ (F.d x.val.1))) :
      F.shape x s / q = 1 := by
    unfold shape
    rw [e,add_sub_cancel_left]
    unfold first
    rw [mul_div_cancel_right₀ _ (F.nonzero x.val.1.property),div_self k]
  refine ⟨fun e => d.offB x s (h _ P_ne e),fun e => d.offD x s (h _ (mul_ne_zero P_ne (F.R_ne x)) ?_)⟩
  exact e.trans (F.normal_second x.val)

end Frame
end SquarePeg.Encounter
