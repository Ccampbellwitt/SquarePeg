import SquarePeg.RadialWitness
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite tags for a folded path

A compact core in the relative interior of a closed set of times meets
only finitely many components. On this core the component assignment is
locally constant in the full time interval. A component is the range
of a continuous path even in the singleton case.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Set Filter
open scoped unitInterval Topology

variable {S K : Set I} {x : I}

theorem component_nhds (h : S ∈ 𝓝 x) : connectedComponentIn S x ∈ 𝓝 x := by
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp h
  have hp : IsPreconnected (Metric.ball x ε) := by
    apply OrdConnected.isPreconnected
    rw [ordConnected_iff]
    intro a ha b hb _ y hy
    simp only [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt] at ha hb ⊢
    have hl : (a : ℝ) ≤ y := hy.1
    have hu : (y : ℝ) ≤ b := hy.2
    constructor <;> linarith
  exact Metric.mem_nhds_iff.mpr ⟨ε,he,hp.subset_connectedComponentIn
    (Metric.mem_ball_self he) hb⟩

theorem component_finite (hc : IsCompact K) (hm : ∀ x ∈ K, S ∈ 𝓝 x) :
    (connectedComponentIn S '' K).Finite := by
  obtain ⟨T,-,ht⟩ := hc.elim_nhds_subcover (connectedComponentIn S)
    (fun x hx => component_nhds (hm x hx))
  refine (T.finite_toSet.image (connectedComponentIn S)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨y,hy,connectedComponentIn_eq hm⟩

theorem component_path (hc : IsClosed S) (hx : x ∈ S) :
    ∃ u : I → I, Continuous u ∧ range u = connectedComponentIn S x := by
  have hm := mem_connectedComponentIn hx
  have cp : IsPreconnected (connectedComponentIn S x) := isPreconnected_connectedComponentIn
  have closed : IsClosed (connectedComponentIn S x) := by
    rw [← closure_eq_iff_isClosed]
    exact Subset.antisymm (cp.closure.subset_connectedComponentIn (subset_closure hm)
      (closure_minimal (connectedComponentIn_subset S x) hc)) subset_closure
  obtain ⟨a,ha⟩ := closed.isCompact.exists_isLeast ⟨x,hm⟩
  obtain ⟨b,hb⟩ := closed.isCompact.exists_isGreatest ⟨x,hm⟩
  refine ⟨fun y => max a (min y b), continuous_const.max (continuous_id.min continuous_const), ?_⟩
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact cp.ordConnected.out ha.1 hb.1 ⟨le_max_left _ _,
      max_le (ha.2 hb.1) (min_le_right _ _)⟩
  · intro hy
    exact ⟨y,(congrArg (max a) (min_eq_left (hb.2 hy))).trans (max_eq_right (ha.2 hy))⟩

/-- `none` covers the unused times and never occurs on the core. -/
def componentTag (K S : Set I) (x : I) : Option ↥(connectedComponentIn S '' K) := by
  classical
  exact if e : connectedComponentIn S x ∈ connectedComponentIn S '' K then
    some ⟨_,e⟩ else none

theorem componentTag_stable (h : S ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, componentTag K S y = componentTag K S x := by
  classical
  filter_upwards [component_nhds h] with y hy
  unfold componentTag
  simp only [connectedComponentIn_eq hy]

def tagPart {K S : Set I} : Option ↥(connectedComponentIn S '' K) → Set I
  | some t => t.val
  | none => ∅

theorem tagPart_componentTag (h : x ∈ K) :
    tagPart (componentTag K S x) = connectedComponentIn S x := by
  classical
  unfold componentTag
  rw [dif_pos (mem_image_of_mem _ h)]
  rfl

end SquarePeg.RadialPhase
