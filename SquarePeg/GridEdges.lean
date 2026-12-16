import SquarePeg.GridCube
import SquarePeg.SupportCut

/-! The localized cube identity compares a chosen lift on one edge
with the lift obtained from a common cut on the other three edges. -/

namespace SquarePeg.Grid
open scoped unitInterval
open SquarePeg.AlignedIncidence SquarePeg.Support Finset

theorem edge_sum_lift {f : I → ℂ} {l : I → ℝ} (cl : Continuous l)
    (el : ∀ t, Circle.exp (l t) = bearing (f t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n → 1 / (n : ℝ) < ε →
      ∑ i ∈ range n, edge f n i = l 1 - l 0 := by
  obtain ⟨ε, hε, step⟩ := delta_lift cl el
  refine ⟨ε, hε, fun n hn hs => ?_⟩
  trans ∑ i ∈ range n, (l (node n (i+1)) - l (node n i))
  · refine sum_congr rfl fun i hi => step _ _ ?_
    rw [dist_comm, node_step hn (mem_range.mp hi)]
    exact hs
  · simpa only [node_last hn, node_zero] using sum_range_sub (fun i => l (node n i)) n

theorem edge_sum_cut {f : I → ℂ} (cf : Continuous f)
    (avoid : ∀ t, f t ≠ 0 ∧ bearing (f t) ≠ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n → 1 / (n : ℝ) < ε →
      ∑ i ∈ range n, edge f n i = cut 0 (bearing (f 1)) - cut 0 (bearing (f 0)) := by
  have cb := continuous_bearing cf (fun t => (avoid t).1)
  have cl : Continuous (fun t => cut 0 (bearing (f t))) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact cut_cont continuousOn_const cb.continuousOn (fun t _ => by simpa using (avoid t).2)
  exact edge_sum_lift cl (fun t => exp_cut 0 (bearing (f t)))

theorem cube_edges {G : Cube → ℂ} {l : I → ℝ} (cg : Continuous G)
    (hr : ∀ t : I, G (0,1,t) ≠ 0 ∧ bearing (G (0,1,t)) ≠ 1)
    (hb : ∀ t : I, G (0,t,0) ≠ 0 ∧ bearing (G (0,t,0)) ≠ 1)
    (ht : ∀ t : I, G (0,t,1) ≠ 0 ∧ bearing (G (0,t,1)) ≠ 1)
    (cl : Continuous l) (el : ∀ t : I, Circle.exp (l t) = bearing (G (0,0,t)))
    (loc : ∃ δ : ℝ, 0 < δ ∧ ∃ h, CubeLocal G h δ) :
    l 1 - l 0 = cut 0 (bearing (G (0,0,1))) - cut 0 (bearing (G (0,0,0))) := by
  obtain ⟨δ, hd, h, hl⟩ := loc
  obtain ⟨a, ha, left⟩ := edge_sum_lift (f := fun t => G (0,0,t)) cl el
  obtain ⟨b, hb', right⟩ := edge_sum_cut (f := fun t => G (0,1,t)) (by fun_prop) hr
  obtain ⟨c, hc, bot⟩ := edge_sum_cut (f := fun t => G (0,t,0)) (by fun_prop) hb
  obtain ⟨d, hd', top⟩ := edge_sum_cut (f := fun t => G (0,t,1)) (by fun_prop) ht
  obtain ⟨m, hs⟩ := exists_nat_one_div_lt (show 0 < min δ (min a (min b (min c d))) by
    positivity)
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos _
  have hs : 1 / (n : ℝ) < min δ (min a (min b (min c d))) := by simpa [n] using hs
  simp only [lt_min_iff] at hs
  obtain ⟨hδ, h₁, h₂, h₃, h₄⟩ := hs
  have eq := cube_flux G h hl n hn hδ
  rw [sum_sub_distrib, sum_sub_distrib, left n hn h₁, right n hn h₂,
    bot n hn h₃, top n hn h₄] at eq
  linarith

end SquarePeg.Grid
