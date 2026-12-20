import SquarePeg.RunMeets
import SquarePeg.RunReturn

/-! Pair the two orders on every short comparison on one global family. -/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Run Test Exchange

variable {γ : ℝ → ℂ} {a : Sectors γ} {p q u v : Plane} {b δ : ℝ} {K : Set Plane}

/-- Positive separation with zero interior reading on the whole
connected union, and both local counts available on arbitrarily
large compact subsets of the short strip. -/
structure Crosses (a : Sectors γ) (b : ℝ) (p q : Plane) (K : Set Plane) : Prop where
  chain : Exhausted K
  sub : K ⊆ hits a
  label : ∀ z ∈ K, Test.G.inside a z = 0 ∧ 0 < Test.G.span a z
  side : (∀ z ∈ K, a.ρ (atPair γ Test.G.W z) < 0) ∨
    (∀ z ∈ K, 0 < a.ρ (atPair γ Test.G.W z))
  left : Captures (r a) (charge a) p q (band b) K
  right : Captures (r a) (complement a) p q (band b) K

theorem segment_compact (p q : Plane) : IsCompact (segment ℝ p q) := by
  rw [← Path.range_segment]
  exact isCompact_range (Path.segment p q).continuous

namespace Short
variable (s : Short a b) (h : Calibrated a)
include s h

theorem sustained (miss : ¬ HasCenteredSquare (range γ))
    (link : Links (r a) (band 1) p q) (m : p ∈ band b) (n : q ∈ band b)
    (hp : 1/2 < Test.G.level a p) (hq : Test.G.level a q < 1/2) :
    ∃ K, Crosses a b p q K ∧
      Sustains (r a) (charge a) (group a) p q (band b) (band 1) K ∧
      Sustains (r a) (complement a) (-group a) p q (band b) (band 1) K := by
  have cr : Continuous (r a) := a.cr.comp (pred_cont h.cont)
  obtain ⟨cn,cp⟩ := s.bits h
  have l : 1 ≤ near (Test.G.level a p) := Int.le_floor.mpr (by push_cast; linarith)
  have w : near (Test.G.level a q) < 1 := Int.floor_lt.mpr (by push_cast; linarith)
  have ne : minus a p ≠ minus a q := by simp [minus,threshold,l,not_le.mpr w]
  obtain ⟨A,sa,ca,free⟩ := link.free (group a)
  obtain ⟨_,_,_,_,mp,mq,neg⟩ := link
  obtain ⟨K,e,t,first,last⟩ :=
    sustain_both (j := charge a) cr (band_open _) (band_convex _) (band_open _) (band_convex _)
      s.strip m n (Run.charge_cont cn cp) (group_cont h)
      (initial cn cp (neg p mp).le (neg q mq).le ne) sa ca free
  have sub : K ⊆ hits a := t
  refine ⟨K,⟨e,t,?_,?_,first.captures,last.captures⟩,first,last⟩
  · obtain ⟨z,⟨zk,zm⟩,hz,j⟩ := first.captures.meet ((band_convex b).segment_subset m n)
      (segment_compact p q) (convex_segment (𝕜 := ℝ) p q).isPreconnected
      (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    have label := (s.unit_charge h (show z ∈ band b from
      ((band_convex b).segment_subset m n) zm) hz j).2
    intro y hy
    have a₀ : group a y = 1 :=
      (e.1.isPreconnected.constant ((group_cont h).mono sub) hy zk).trans label
    unfold group at a₀
    split at a₀
    · assumption
    norm_num at a₀
  apply fixed_sign e.1 (a.cr.comp (Test.G.continuous h.cont).2.2.2).continuousOn
  intro z hz l
  exact miss (Test.G.square (mem_range_self _) (mem_range_self _)
    (h.ne (sub hz).1.1 (sub hz).1.2) ((a.boundary _).mp (sub hz).2)
    ((a.boundary _).mp l))

theorem crosses (miss : ¬ HasCenteredSquare (range γ))
    (link : Links (r a) (band 1) p q) (m : p ∈ band b) (n : q ∈ band b)
    (hp : 1/2 < Test.G.level a p) (hq : Test.G.level a q < 1/2) :
    ∃ K, Crosses a b p q K := by
  obtain ⟨K,d,_⟩ := s.sustained h miss link m n hp hq
  exact ⟨K,d⟩

end Short

theorem stage (e : Exhausted K) {x y : Plane} (a : x ∈ K) (b : y ∈ K) :
    ∃ L ⊆ K, IsCompact L ∧ IsConnected L ∧ x ∈ L ∧ y ∈ L := by
  obtain ⟨_,L,m,c,rfl⟩ := e
  obtain ⟨n,hx⟩ := mem_iUnion.mp a
  obtain ⟨k,hy⟩ := mem_iUnion.mp b
  exact ⟨_,subset_iUnion L (max n k),(c _).1,(c _).2,
    m (le_max_left _ _) hx,m (le_max_right _ _) hy⟩

namespace Crosses
variable (d : Crosses a b p q K) (s : Short a b) (h : Calibrated a)
include d s h

theorem paired (l : Links (r a) (band b) p u) (w : Links (r a) (band b) q v)
    (hu : u ∈ band b) (hv : v ∈ band b) :
    (∃ z ∈ K ∩ segment ℝ u v, 3/4 < Test.G.span a z) ∧
    (∃ z ∈ K ∩ segment ℝ u v, Test.G.span a z < 1/4) := by
  have c := (band_convex b).segment_subset hu hv
  have a₀ := segment_compact u v
  have a₁ := (convex_segment (𝕜 := ℝ) u v).isPreconnected
  have x := left_mem_segment ℝ u v
  have y := right_mem_segment ℝ u v
  obtain ⟨z,m,e,j⟩ := d.left.join l w c a₀ a₁ x y
  obtain ⟨z',m',e',j'⟩ := d.right.join l w c a₀ a₁ x y
  exact ⟨⟨z,m,(s.selected h (c m.2) e j).2⟩,⟨z',m',(s.late h (c m'.2) e' j').2.2⟩⟩

end Crosses
end SquarePeg.SidePasting.Diagonal
