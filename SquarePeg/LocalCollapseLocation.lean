import SquarePeg.EventualChartObstruction
import Mathlib

/-!
# Excluding a collapse location in a regular chart

If three square vertices converge to a point in an open region,
they eventually lie in that region. Combining this with the
eventual graph obstruction excludes such a sequence when the
approximating curves have a common Lipschitz constant L < 1.
This is conditional and does not cover all Jordan-curve points.
-/

namespace SquarePeg

instance : TopologicalSpace Point :=
  TopologicalSpace.induced (fun p : Point => (p.x, p.y)) inferInstance

theorem no_square_collapse_at_uniform_chart_point
    (C : ℕ → Set Point) (region : Set Point) (p : Point)
    (a b u v : ℕ → ℝ) (L : ℝ)
    (hopen : IsOpen region) (hp : p ∈ region)
    (hL : L < 1)
    (hgraph : ∀ᶠ n in Filter.atTop,
      LocallyGraphLipschitz (C n) region L)
    (h0C : ∀ᶠ n in Filter.atTop,
      vertex0 (a n) (b n) (u n) (v n) ∈ C n)
    (h1C : ∀ᶠ n in Filter.atTop,
      vertex1 (a n) (b n) (u n) (v n) ∈ C n)
    (h3C : ∀ᶠ n in Filter.atTop,
      vertex3 (a n) (b n) (u n) (v n) ∈ C n)
    (ht0 : Filter.Tendsto
      (fun n => vertex0 (a n) (b n) (u n) (v n))
      Filter.atTop (nhds p))
    (ht1 : Filter.Tendsto
      (fun n => vertex1 (a n) (b n) (u n) (v n))
      Filter.atTop (nhds p))
    (ht3 : Filter.Tendsto
      (fun n => vertex3 (a n) (b n) (u n) (v n))
      Filter.atTop (nhds p))
    (hnonzero : ∀ᶠ n in Filter.atTop,
      u n ≠ 0 ∨ v n ≠ 0) : False := by
  have hreg : region ∈ nhds p := hopen.mem_nhds hp
  have hr0 := ht0.eventually hreg
  have hr1 := ht1.eventually hreg
  have hr3 := ht3.eventually hreg
  have h0 : ∀ᶠ n in Filter.atTop,
      vertex0 (a n) (b n) (u n) (v n) ∈ C n ∩ region := by
    filter_upwards [h0C, hr0] with n hc hr
    exact ⟨hc, hr⟩
  have h1 : ∀ᶠ n in Filter.atTop,
      vertex1 (a n) (b n) (u n) (v n) ∈ C n ∩ region := by
    filter_upwards [h1C, hr1] with n hc hr
    exact ⟨hc, hr⟩
  have h3 : ∀ᶠ n in Filter.atTop,
      vertex3 (a n) (b n) (u n) (v n) ∈ C n ∩ region := by
    filter_upwards [h3C, hr3] with n hc hr
    exact ⟨hc, hr⟩
  exact no_eventual_squares_in_uniform_graph_chart
    C region a b u v L hL hgraph h0 h1 h3 hnonzero

end SquarePeg
