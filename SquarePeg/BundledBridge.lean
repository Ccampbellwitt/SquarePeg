import SquarePeg.Approximation
import SquarePeg.LocalGraph
import Mathlib

/-!
# Bundled geometric and analytic bridge

This file packages three stages:
1. A zero-side-length limit is incompatible with a fixed positive bound.
2. Noncollapse can be obtained from an eventual (rather than global) bound.
3. A uniform local graph barrier excludes squares whose three relevant
   vertices lie in a common chart.

None of these claims supplies the required uniform lower bound for all
Jordan curves.
-/

namespace SquarePeg

/-- An eventual positive lower bound persists in a convergent sequence. -/
theorem eventual_side_bound_at_limit
    (s : ℕ → Parameters) (p : Parameters)
    (hs : Filter.Tendsto s Filter.atTop (nhds p))
    (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ᶠ n in Filter.atTop,
      δ ≤ sideSq (s n).2.1 (s n).2.2) :
    p.2.1 ≠ 0 ∨ p.2.2 ≠ 0 := by
  have hside : Filter.Tendsto (fun n => sideSq (s n).2.1 (s n).2.2)
      Filter.atTop (nhds (sideSq p.2.1 p.2.2)) := by
    have hc : Continuous (fun q : Parameters => sideSq q.2.1 q.2.2) := by
      unfold sideSq
      fun_prop
    exact (hc.tendsto p).comp hs
  have hclosed : δ ≤ sideSq p.2.1 p.2.2 :=
    (isClosed_Ici : IsClosed (Set.Ici δ)).mem_of_tendsto hside hbound
  exact nondegenerate_of_sideSq_lower_bound p.2.1 p.2.2 δ hδ hclosed

/-- A nondegenerate limiting square contradicts a claimed zero side vector. -/
theorem noncollapse_excludes_zero_limit
    (s : ℕ → Parameters) (p : Parameters)
    (hs : Filter.Tendsto s Filter.atTop (nhds p))
    (δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ᶠ n in Filter.atTop,
      δ ≤ sideSq (s n).2.1 (s n).2.2)
    (hzero : p.2.1 = 0 ∧ p.2.2 = 0) : False := by
  rcases eventual_side_bound_at_limit s p hs δ hδ hbound with h | h
  · exact h hzero.1
  · exact h hzero.2

/-- Uniform local graph regularity is incompatible with a family of
nondegenerate squares lying entirely in that chart. -/
theorem uniform_chart_rules_out_collapsing_family
    (C : ℕ → Set Point) (region : Set Point)
    (a b u v : ℕ → ℝ) (L : ℝ)
    (hgraph : ∀ n, LocallyGraphLipschitz (C n) region L)
    (hL : L < 1)
    (h0 : ∀ n, vertex0 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (h1 : ∀ n, vertex1 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (h3 : ∀ n, vertex3 (a n) (b n) (u n) (v n) ∈ C n ∩ region)
    (hnonzero : ∀ n, u n ≠ 0 ∨ v n ≠ 0) : False := by
  exact no_family_of_squares_in_uniform_graph_chart
    C region a b u v L hgraph hL h0 h1 h3 hnonzero

end SquarePeg
