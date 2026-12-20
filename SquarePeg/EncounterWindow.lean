import SquarePeg.EncounterJoint
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# A protected subinterval of any open interval of relative scales

The conclusion is simultaneous coverage by a compact set. Its
components are not asserted to cover the interval individually.
-/
namespace SquarePeg.Encounter
open Set Real Topology

variable {X : Type*} [TopologicalSpace X] [SigmaCompactSpace X]

theorem window {q : X → ℝ} (c : Continuous q) {a b : ℝ}
    (h : a < b) (cov : Ioo a b ⊆ range q) :
    ∃ (S : Set X) (u v : ℝ), IsCompact S ∧ u < v ∧ Icc u v ⊆ Ioo a b ∧
      Icc u v ⊆ q '' S := by
  let A := fun n => q '' compactCovering X n ∪ (Ioo a b)ᶜ
  have closed (n) : IsClosed (A n) :=
    ((isCompact_compactCovering X n).image c).isClosed.union isOpen_Ioo.isClosed_compl
  have allA : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases m : y ∈ Ioo a b
    · obtain ⟨x,rfl⟩ := cov m
      obtain ⟨n,hn⟩ := mem_iUnion.mp
        (show x ∈ ⋃ n, compactCovering X n by rw [iUnion_compactCovering]; trivial)
      exact mem_iUnion.mpr ⟨n,.inl ⟨x,hn,rfl⟩⟩
    exact mem_iUnion.mpr ⟨0,.inr m⟩
  obtain ⟨y,k,e⟩ := (dense_iUnion_interior_of_closed closed allA).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr h)
  obtain ⟨n,hn⟩ := mem_iUnion.mp k
  obtain ⟨r,s,o,f⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.inter isOpen_Ioo).mem_nhds (show y ∈ interior (A n) ∩ Ioo a b from ⟨hn,e⟩))
  obtain ⟨u,ru,uy⟩ := exists_between o.1
  obtain ⟨v,yv,vs⟩ := exists_between o.2
  have sub := (Icc_subset_Ioo ru vs).trans f
  exact ⟨_,u,v,isCompact_compactCovering X n,uy.trans yv,
    fun _ m => (sub m).2,fun _ m => (interior_subset (sub m).1).resolve_right
      (fun h => h (sub m).2)⟩

/-- The compact interval can be protected for every positive continuous
gauge at once, with the lower bound depending on the gauge. -/
theorem protected_window {q : X → ℝ} (c : Continuous q) {a b : ℝ}
    (h : a < b) (cov : Ioo a b ⊆ range q) :
    ∃ (S : Set X) (u v : ℝ), IsCompact S ∧ u < v ∧ Icc u v ⊆ Ioo a b ∧
      Icc u v ⊆ q '' S ∧ ∀ g : X → ℝ, Continuous g → (∀ x, 0 < g x) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ g x := by
  obtain ⟨S,u,v,k,l,m,n⟩ := window c h cov
  obtain ⟨x,hx,_⟩ := n (left_mem_Icc.mpr l.le)
  refine ⟨S,u,v,k,l,m,n,fun g cg pg => ?_⟩
  obtain ⟨y,_,e⟩ := k.exists_isMinOn ⟨x,hx⟩ cg.continuousOn
  exact ⟨g y,pg y,fun _ ha => e ha⟩

end SquarePeg.Encounter
