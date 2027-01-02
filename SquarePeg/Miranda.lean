import SquarePeg.CubicalFaces
import SquarePeg.GridCube

/-!
# Poincaré–Miranda on a cube indexed by any finite type

The signs on the two opposite faces can be weak. The binary color of a
zero is assigned so that the discrete face conditions still hold.
-/

noncomputable section
namespace SquarePeg.Cubical
open scoped unitInterval
open Finset Set

variable {ι : Type*}

/-- Opposite weak signs. Coordinates are independent interval parameters. -/
def Faces (F : (ι → I) → ι → ℝ) : Prop :=
  ∀ i x, (x i = 0 → F x i ≤ 0) ∧ (x i = 1 → 0 ≤ F x i)

def sample (N : ℕ) (x : Node ι) : ι → I := fun i => Grid.node N (x i)

def color (F : (ι → I) → ι → ℝ) (i : ι) (x : ι → I) : Bit :=
  if x i = 0 ∨ F x i < 0 then 0 else 1

variable {F : (ι → I) → ι → ℝ} {N : ℕ}

theorem Faces.sides (hf : Faces F) (hN : 0 < N) :
    Sides N (fun i x => color F i (sample N x)) := by
  intro i x
  constructor
  · intro h
    exact if_pos (.inl (by simp [sample,h]))
  · intro h
    have he : sample N x i = 1 := by simp [sample,h,Grid.node_last hN]
    exact if_neg (not_or.mpr ⟨by rw [he]; exact one_ne_zero,
      not_lt.mpr ((hf i _).2 he)⟩)

theorem Faces.of_color_change (hf : Faces F) {i : ι} {x y : ι → I}
    (h : color F i y ≠ color F i x) : |F x i| ≤ |F y i - F x i| := by
  have nonpos (z : ι → I) (ha : z i = 0 ∨ F z i < 0) : F z i ≤ 0 :=
    ha.elim (hf i z).1 (fun t => t.le)
  unfold color at h
  split at h <;> rename_i hy <;> split at h <;> rename_i hx
  · exact (h rfl).elim
  · have hp := nonpos y hy
    have hn := le_of_not_gt (not_or.mp hx).2
    rw [abs_of_nonneg hn,abs_of_nonpos (by linarith : F y i - F x i ≤ 0)]
    linarith
  · have hp := nonpos x hx
    have hn := le_of_not_gt (not_or.mp hy).2
    rw [abs_of_nonpos hp,abs_of_nonneg (by linarith : 0 ≤ F y i - F x i)]
    linarith
  · exact (h rfl).elim

variable [Fintype ι]

theorem sample_dist {s : Finset ι} {x y : Node ι} (hN : 0 < N)
    (hx : ∀ i ∈ s, x i < N) (hy : Corner s x y) :
    dist (sample N y) (sample N x) ≤ 1/(N : ℝ) := by
  refine (dist_pi_le_iff (by positivity : 0 ≤ 1/(N : ℝ))).mpr ?_
  intro i
  obtain ⟨a,b,c⟩ := hy i
  change dist (Grid.node N (y i)) (Grid.node N (x i)) ≤ _
  by_cases he : y i = x i
  · rw [he,dist_self]; positivity
  have hi : i ∈ s := by_contra fun h => he (c h)
  rw [show y i = x i + 1 by omega,Grid.node_step hN (hx i hi)]

/-- Every sufficiently small mesh contains a cell witnessing all
coordinates simultaneously within any positive tolerance. -/
theorem approximate (hf : Faces F) (hN : 0 < N) {ε : ℝ} (he : 0 < ε)
    (hc : ∀ x y, dist y x ≤ 1/(N : ℝ) → dist (F y) (F x) < ε) :
    ∃ x, ‖F x‖ < ε := by
  classical
  let s : Finset ι := Finset.univ
  obtain ⟨x,hx,hw⟩ := colored_cell s.nodup_toList (hf.sides hN)
  refine ⟨sample N x,(pi_norm_lt_iff he).mpr ?_⟩
  intro i
  obtain ⟨y,hy,hxy⟩ := hw i (by simp [s])
  have ht := sample_dist hN (fun j hj => hx j (List.mem_toFinset.mp hj)) hy
  have hl := (dist_le_pi_dist _ _ i).trans_lt (hc _ _ ht)
  rw [Real.dist_eq] at hl
  exact (hf.of_color_change hxy).trans_lt hl

/-- Poincaré–Miranda. All coordinates vanish at one point of the
closed cube. This also includes the empty index type. -/
theorem miranda (hc : Continuous F) (hf : Faces F) : ∃ x, F x = 0 := by
  obtain ⟨x,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.norm.continuousOn
  by_cases hz : F x = 0
  · exact ⟨x,hz⟩
  have he := norm_pos_iff.mpr hz
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) _ he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  have hn' : 1/(↑(n+1 : ℕ) : ℝ) < δ := by simpa using hn
  obtain ⟨y,hy⟩ := approximate hf (Nat.succ_pos n) he
    (fun _ _ h => hδ (h.trans_lt hn'))
  exact ((not_le_of_gt hy) (hmin (mem_univ y))).elim

end SquarePeg.Cubical
