import SquarePeg.CollapseExceptional
import Mathlib

/-!
# Topology of the square-collapse exceptional locus

The uniformly regular locus is open: a chart that works at one point
works at every point of its open region. Consequently, the exceptional
locus is closed. These statements do not imply that the exceptional
locus is small or that square collapse is impossible on it.
-/

namespace SquarePeg

theorem uniformChartRegularAt_of_region
    (C : ℕ → Set Point) (region : Set Point) (L : ℝ)
    (hopen : IsOpen region) (hL : L < 1)
    (hgraph : ∀ᶠ n in Filter.atTop,
      LocallyGraphLipschitz (C n) region L)
    {p : Point} (hp : p ∈ region) :
    UniformChartRegularAt C p :=
  ⟨region, L, hopen, hp, hL, hgraph⟩

theorem isOpen_uniformChartRegular (C : ℕ → Set Point) :
    IsOpen {p : Point | UniformChartRegularAt C p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨region, L, hopen, hpregion, hL, hgraph⟩ := hp
  apply Filter.mem_of_superset (hopen.mem_nhds hpregion)
  intro q hq
  exact uniformChartRegularAt_of_region C region L hopen hL hgraph hq

theorem isClosed_uniformChartExceptional (C : ℕ → Set Point) :
    IsClosed (UniformChartExceptional C) := by
  change IsClosed ({p : Point | UniformChartRegularAt C p}ᶜ)
  exact (isOpen_uniformChartRegular C).isClosed_compl

theorem uniformChartExceptional_contains_collapse_limits
    (C : ℕ → Set Point) (p : Point)
    (a b u v : ℕ → ℝ)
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
      u n ≠ 0 ∨ v n ≠ 0) :
    p ∈ UniformChartExceptional C :=
  square_collapse_limit_mem_exceptional C p a b u v
    h0C h1C h3C ht0 ht1 ht3 hnonzero

end SquarePeg


namespace SquarePeg

/-- A compact set meeting disjoint open covering regions meets only
finitely many of them. This does not require a countable index type. -/
theorem compact_disjoint_open_localization {X I : Type*}
    [TopologicalSpace X] (K : Set X) (U : I → Set X)
    (hK : IsCompact K) (hopen : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i)
    (hdisj : ∀ i j x, x ∈ U i → x ∈ U j → i=j) :
    ∃ t : Finset I, ∀ i, (∃ x ∈ K, x ∈ U i) → i ∈ t := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U hopen hcover
  refine ⟨t,?_⟩
  intro i hi
  obtain ⟨x,hxK,hxi⟩ := hi
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (ht hxK)
  obtain ⟨hjt,hxj⟩ := Set.mem_iUnion.mp hj
  have he := hdisj i j x hxi hxj
  simpa [he] using hjt

/-- Vanishing annular contributions only imply a constant cutoff index;
they cannot determine its initial value. -/
theorem annular_index_constant (I S : ℕ → ZMod 2)
    (hstep : ∀ n, I (n+1)=I n+S n)
    (hz : ∀ n, S n=0) :
    ∀ n, I n=I 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa [hz n,ih] using hstep n

theorem annular_index_odd_countermodel :
    ∃ I S : ℕ → ZMod 2,
      (∀ n, I (n+1)=I n+S n) ∧
      (∀ n, S n=0) ∧ (∀ n, I n=1) := by
  refine ⟨fun _ => 1,fun _ => 0,?_,?_,?_⟩ <;> simp

theorem odd_index_survives_zero_tail (outer tail : ZMod 2)
    (htotal : outer+tail=1) (htail : tail=0) :
    outer=1 := by simpa [htail] using htotal

end SquarePeg
