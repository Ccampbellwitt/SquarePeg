import SquarePeg.TransportShared
import SquarePeg.TransportCover

/-! Two families actually cover one common neighborhood in the real lift. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

open Exchange

theorem free_gap {V : I → ℂ} (cw : Continuous W) (cv : Continuous V)
    (c : Continuous γ) (m : z ∈ Ioo d (d+1)) (e : γ z ∉ range W) (f : γ z ∉ range V) :
    ∃ l u, z ∈ Ioo l u ∧ Icc l u ⊆ Ioo d (d+1) ∧
      (∀ t, ∀ y ∈ Icc l u, W t ≠ γ y) ∧ (∀ t, ∀ y ∈ Icc l u, V t ≠ γ y) := by
  have a := ((isCompact_range cw).union (isCompact_range cv)).isClosed.isOpen_compl
  have w := (isOpen_Ioo.inter (a.preimage c)).mem_nhds
    (show z ∈ Ioo d (d+1) ∩ γ ⁻¹' (range W ∪ range V)ᶜ from
      ⟨m,fun r => r.elim e f⟩)
  obtain ⟨l,u,_,h,s⟩ := exists_Icc_mem_subset_of_mem_nhds w
  have j := mem_interior_iff_mem_nhds.mpr h
  rw [interior_Icc] at j
  exact ⟨l,u,j,fun _ y => (s y).1,
    fun t _ k b => (s k).2 (.inl ⟨t,b⟩),fun t _ k b => (s k).2 (.inr ⟨t,b⟩)⟩

variable {j k : Test} {p q v w : Plane} {S T : Set Plane}

def Together (j k : Test) (a : Sectors γ) (p q v w : Plane) (d z : ℝ) :=
  ∃ l u, z ∈ Ioo l u ∧ Icc l u ⊆ Ioo d (d+1) ∧
    ∃ K L, Covers j a p q l u K ∧ Covers k a v w l u L

theorem together (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (g : Joined j a p q d S) (i : Joined k a v w d T)
    (m : z ∈ Ioo d (d+1))
    (e : γ z ∉ range (probe j γ p q)) (f : γ z ∉ range (probe k γ v w))
    (a₀ : Active a (probe j γ p q) (probe k γ v w) d z) :
    Together j k a p q v w d z := by
  obtain ⟨l,u,t,s,c,b⟩ := free_gap (probe_cont j h p q) (probe_cont k h v w) h.cont m e f
  obtain ⟨K,r⟩ := g.cover h miss (Ioo_subset_Icc_self t) m c a₀.1
  obtain ⟨L,n⟩ := i.cover h miss (Ioo_subset_Icc_self t) m b a₀.2
  exact ⟨l,u,t,s,K,L,r,n⟩

end SquarePeg.Transport
