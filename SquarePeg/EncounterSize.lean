import SquarePeg.EncounterProtected
import SquarePeg.EncounterCross

/-!
# Proper physical size in a fixed pair of angular sheets

No escape within positive superlevels is possible. In particular,
changing the angular sheets cannot be used to account for escape.
-/
noncomputable section
namespace SquarePeg.Encounter
open Set Real Topology
open scoped unitInterval

theorem Readings.closed_sheet {X : Type*} [MetricSpace X] {t : X → I} {z w : X → ℂ}
    (l : Readings t z w) (n : ℤ × ℤ) : IsClosed (l.fiber n) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact Filter.mem_of_superset ((l.open_sheet (l.sheet x)).mem_nhds (show l.sheet x = _ from rfl))
    (fun y h k => hx ((Eq.symm h).trans k))

namespace Frame
variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} (F : Frame Γ K)
    {H : Set (ℝ × ℝ)}

def side (x : K) := dist (Γ (F.b x)) (Γ (F.d x))

theorem cside : Continuous F.side := (F.cg.comp F.cb).dist (F.cg.comp F.cd)

theorem live_of_pos (x : K) (h : 0 < F.side x) : x ∈ F.live := by
  unfold side at h
  constructor
  · refine ((F.bc x).trans (F.last x)).lt_of_ne fun e => ?_
    rw [e,dist_self] at h
    exact lt_irrefl _ h
  · refine (F.wrap x).lt_of_ne fun e => ?_
    rw [e,F.period,dist_self] at h
    exact lt_irrefl _ h

theorem compact_side [CompactSpace K] (c : ℝ) (h : 0 < c) :
    IsCompact {p : ↥F.live × I | c ≤ F.side p.1} := by
  rw [(embedding F.live).isCompact_iff]
  have eq : inc F.live '' {p : ↥F.live × I | c ≤ F.side p.1} =
      {p : K × I | c ≤ F.side p.1} := by
    ext p
    constructor
    · rintro ⟨x,m,rfl⟩
      exact m
    exact fun m => ⟨(⟨p.1,F.live_of_pos _ (h.trans_le m)⟩,p.2),m,rfl⟩
  rw [eq]
  exact (isClosed_le continuous_const (F.cside.comp continuous_fst)).isCompact

namespace Calibrated
variable {F} (d : F.Calibrated H) (n : ℤ × ℤ)

def size (x : d.readings.fiber n) := F.side x.val.val.val.1

theorem csize : Continuous (d.size n) :=
  F.cside.comp (continuous_subtype_val.comp (continuous_fst.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))

theorem superlevels [CompactSpace K] (s : Second Γ H) (c : ℝ) (h : 0 < c) :
    IsCompact {x | c ≤ d.size n x} := by
  have b : IsClosed d.readings.band := (isClosed_Icc.preimage d.readings.cz.norm).inter
    (isClosed_le (d.readings.cb.mul d.readings.cc.neg) continuous_const)
  exact (d.readings.closed_sheet n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (b.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((F.order_closed s).1.isClosedEmbedding_subtypeVal.isCompact_preimage
    (F.compact_side c h)))

end Calibrated
end Frame
end SquarePeg.Encounter
