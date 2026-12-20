import SquarePeg.ClipSplit

/-!
# The two readings of the same G contact

The full-strip lift lies after the second mark. Subtract one
period for the first center choice and reverse time for the other.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Real Test Run Filter Topology

variable {γ : ℝ → ℂ} {a : Sectors γ} (h : Calibrated a) {z : Plane}

def origin (a : Sectors γ) (z : Plane) := z.2 + Test.G.span a z - 1
def opposite (a : Sectors γ) (z : Plane) := -((rev z).2 + Test.G.span a (rev z))

theorem group_ne (u : group a z ≠ 0) :
    Test.G.inside a z = 0 ∧ 0 < Test.G.span a z := by
  by_contra m
  exact u (if_neg m)

theorem in_rev {b : ℝ} (m : z ∈ band b) : rev z ∈ band b := by
  change z ∈ rev ⁻¹' band b
  rwa [rev_band]

include h

theorem first_scan : Scan γ a.ρ (pred γ) (origin a) (group a) := by
  have c := (angle_data h).2.1
  refine ⟨h.cont,h.periodic,fun _ m => h.ne m.1 m.2,fun _ => h.small,
    a.cr,pred_cont h.cont,ratio γ,h.local_chart,group_cont h,
    (continuous_snd.continuousOn.add c).sub continuousOn_const,?_⟩
  intro z m e t
  obtain ⟨eq,l⟩ := position h m e
  have p := (group_ne t).2
  unfold origin
  rw [h.periodic.sub_eq]
  exact ⟨by linarith,by linarith,eq⟩

theorem second_scan :
    Scan (backward γ) a.ρ (pred γ ∘ rev) (opposite a) ((-group a) ∘ rev) := by
  have s : MapsTo rev {z ∈ band 1 | (a.ρ ∘ (pred γ ∘ rev)) z = 0} (hits a) :=
    fun _ m => ⟨in_rev m.1,m.2⟩
  have cp := (pred_cont h.cont).comp continuous_rev
  have c := (angle_data h).2.1
  refine ⟨h.cont.comp continuous_id.neg,?_,?_,?_,a.cr,cp,reverse_ratio,back_chart h,
    (group_cont h).neg.comp continuous_rev.continuousOn s,
    ((continuous_snd.continuousOn.add c).neg.comp continuous_rev.continuousOn s),?_⟩
  · intro x
    change γ (-(x+1)) = γ (-x)
    rw [show -(x+1) = -x-1 by ring,h.periodic.sub_eq]
  · intro z m
    exact (h.ne (in_rev m).1 (in_rev m).2).symm
  · intro ε e
    obtain ⟨b,p,t⟩ := h.small e
    refine ⟨b,p,?_⟩
    intro z m
    change dist (γ (-z.1)) (γ (-z.2)) < ε
    rw [dist_comm]
    exact t (rev z) (in_rev m)
  intro z m e t
  have n : group a (rev z) ≠ 0 := by simpa using t
  obtain ⟨eq,l⟩ := position h (in_rev m) e
  have p := (group_ne n).2
  unfold opposite backward
  simp only [rev_fst,rev_snd] at l
  refine ⟨?_,?_,?_⟩
  · rw [rev_snd]; linarith
  · rw [rev_snd]; linarith
  rw [neg_neg]
  exact eq

end SquarePeg.SidePasting.Diagonal
