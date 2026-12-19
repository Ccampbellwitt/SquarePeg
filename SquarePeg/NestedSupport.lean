import SquarePeg.ClopenSupport

/-!
# Nested connected sets detected on every compact stage

The base point is chosen on the first stage. Its successive images
belong to supported components at every later stage, even when the
component maps are many to one. The only compatibility of weights
required is equality on a clopen set and its inverse image.
-/
namespace SquarePeg.LocalDegree
open Set

variable {Z : ℕ → Type*} [∀ n, MetricSpace (Z n)] [∀ n, CompactSpace (Z n)]
  {R : Type*} [AddZeroClass R]

structure Stages (Z : ℕ → Type*) [∀ n, MetricSpace (Z n)] (R : Type*) [AddZeroClass R] where
  step : ∀ n, Z n → Z (n+1)
  cont : ∀ n, Continuous (step n)
  d : ∀ n, Weight (Z n) R
  nonzero : (d 0).val univ ≠ 0
  comp : ∀ n U, IsClopen U → (d (n+1)).val U = (d n).val (step n ⁻¹' U)

namespace Stages

variable (s : Stages Z R)

def up : ∀ n, Z 0 → Z n
  | 0 => id
  | n+1 => s.step n ∘ up n

omit [∀ n, CompactSpace (Z n)] in
theorem up_cont (n : ℕ) : Continuous (s.up n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (s.cont n).comp ih

omit [∀ n, CompactSpace (Z n)] in
theorem total (n : ℕ) : (s.d n).val univ ≠ 0 := by
  induction n with
  | zero => exact s.nonzero
  | succ n ih =>
    rw [s.comp n univ isClopen_univ,preimage_univ]
    exact ih

def good (n : ℕ) : Set (Z 0) := {x | ∀ i ≤ n, s.up i x ∈ (s.d i).support}

omit [∀ n, CompactSpace (Z n)] in
theorem good_closed (n : ℕ) : IsClosed (s.good n) := by
  rw [show s.good n = ⋂ i ≤ n, s.up i ⁻¹' (s.d i).support by ext; simp [good]]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    (s.d i).support_closed.preimage (s.up_cont i)

theorem ancestor (n : ℕ) (y : Z n) (hy : y ∈ (s.d n).support) :
    ∃ x ∈ s.good n, s.up n x ∈ connectedComponent y := by
  induction n with
  | zero =>
    refine ⟨y,?_,mem_connectedComponent⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hy
  | succ n ih =>
    obtain ⟨z,hz,zy⟩ := (s.d n).lift_component _ (s.cont n) (s.comp n) hy
    obtain ⟨x,hx,xz⟩ := ih z hz
    have xy : s.up (n+1) x ∈ connectedComponent y := by
      rw [connectedComponent_eq zy]
      exact (s.cont n).mapsTo_connectedComponent z xz
    refine ⟨x,?_,xy⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · exact (s.d _).saturated hy xy
    exact hx i (Nat.le_of_lt_succ lt)

theorem common_support : ∃ x : Z 0, ∀ n, s.up n x ∈ (s.d n).support := by
  have ne (n : ℕ) : (s.good n).Nonempty := by
    obtain ⟨y,_,hy⟩ := (s.d n).supported_piece isClopen_univ (s.total n)
    obtain ⟨x,hx,_⟩ := s.ancestor n y hy
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s.good (fun n _ h i hi => h i (Nat.le_succ_of_le hi)) ne
    (s.good_closed 0).isCompact s.good_closed
  exact ⟨x,fun n => mem_iInter.mp hx n n le_rfl⟩

/-- The choices at different stages agree along the forward maps.
Every closed test carrying all nonzero pieces of its stage is met. -/
theorem nested :
    ∃ K : ∀ n, Set (Z n), (∀ n, IsCompact (K n) ∧ IsConnected (K n)) ∧
      (∀ n, s.step n '' K n ⊆ K (n+1)) ∧
      (∀ n, K n ⊆ (s.d n).support) ∧
      (∀ n U, IsClopen U → K n ⊆ U →
        ∃ V, IsClopen V ∧ V ⊆ U ∧ (s.d n).val V ≠ 0) ∧
      (∀ n F, IsClosed F → (∀ V, IsClopen V → Disjoint V F → (s.d n).val V = 0) →
        (K n ∩ F).Nonempty) := by
  obtain ⟨x,hx⟩ := s.common_support
  exact ⟨fun n => connectedComponent (s.up n x),
    fun _ => ⟨isClosed_connectedComponent.isCompact,isConnected_connectedComponent⟩,
    fun n => (s.cont n).image_connectedComponent_subset _,
    fun n => (s.d n).saturated (hx n),
    fun n U hu sub => hx n U hu (sub mem_connectedComponent),
    fun n _ => (s.d n).meets (hx n)⟩

end Stages
end SquarePeg.LocalDegree
