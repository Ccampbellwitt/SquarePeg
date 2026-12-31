import SquarePeg.BoxWinding

/-! Uniform comparison of principal grid increments with genuine path
argument changes near compact sets of nonzero residual values. -/

noncomputable section
namespace SquarePeg.BoxWinding
open Real Filter Mirror Grid DiagonalMeans
open scoped unitInterval

private theorem endpoint_edge_limit {f : I → ℂ} (cf : Continuous f) (hf : ∀ t, f t ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range n, edge f n i = change f := by
  obtain ⟨l,hl⟩ := (show Clear f from ⟨cf,hf⟩).lift
  obtain ⟨ε,hε,H⟩ := edge_sum_lift hl.1 hl.2
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn hs
  exact (H n hn hs).trans hl.eval.symm

section LocalPaths
open Set Metric

/-- On a sufficiently small ball about a nonzero point, endpoint
principal difference equals the continuous change along every path. -/
theorem local_path_delta {z : ℂ} (hz : z ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (f : I → ℂ), Continuous f →
      (∀ t, dist (f t) z < ε) → change f = delta (f 0) (f 1) := by
  obtain ⟨δ,hd,law⟩ := delta_curl hz
  refine ⟨min δ (dist (0:ℂ) z),lt_min hd (dist_pos.mpr hz.symm),?_⟩
  intro f cf hf
  have near (t : I) : dist (f t) z < δ := (hf t).trans_le (min_le_left _ _)
  have nz (t : I) : f t ≠ 0 := by
    intro e
    have a := (hf t).trans_le (min_le_right δ (dist (0:ℂ) z))
    rw [e] at a
    exact (lt_irrefl _ a)
  have self (a : I) : delta (f a) (f a) = 0 := by simp [delta]
  have add (a b d : I) : delta (f a) (f b) + delta (f b) (f d) = delta (f a) (f d) := by
    have q := law (f a) (f b) (f a) (f d) (near a) (near b) (near a) (near d)
    rw [self a] at q
    linarith
  have sums (n : ℕ) (hn : 0 < n) :
      (∑ i ∈ Finset.range n, edge f n i) = delta (f 0) (f 1) := by
    have eq (i : ℕ) : edge f n i =
        delta (f 0) (f (node n (i+1))) - delta (f 0) (f (node n i)) := by
      unfold edge
      linarith [add 0 (node n i) (node n (i+1))]
    simp_rw [eq]
    simpa only [node_last hn,node_zero,self,sub_zero] using
      Finset.sum_range_sub (fun i => delta (f 0) (f (node n i))) n
  obtain ⟨n,e,hn⟩ := ((endpoint_edge_limit cf nz).and (eventually_gt_atTop (0:ℕ))).exists
  exact e.symm.trans (sums n hn)

/-- Uniform exact path comparison near a compact zero-free set. -/
theorem compact_path_delta {F : Box → ℂ} (cF : Continuous F)
    {K : Set Box} (kK : IsCompact K) (nz : ∀ x ∈ K, F x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ p : I → Box, Continuous p →
      (∀ t, dist (p t) x < ε) → change (F ∘ p) = delta (F (p 0)) (F (p 1)) := by
  let good := fun U : Set Box => ∀ (p : I → Box), Continuous p →
    (∀ t, p t ∈ U) → change (F ∘ p) = delta (F (p 0)) (F (p 1))
  let cover := {U : Set Box | IsOpen U ∧ good U}
  have full : K ⊆ ⋃₀ cover := by
    intro x hx
    obtain ⟨ε,he,loc⟩ := local_path_delta (nz x hx)
    refine mem_sUnion.mpr ⟨F ⁻¹' ball (F x) ε,
      ⟨isOpen_ball.preimage cF,?_⟩,mem_ball_self he⟩
    intro p cp h
    exact loc (F ∘ p) (cF.comp cp) h
  obtain ⟨δ,hd,small⟩ := lebesgue_number_lemma_of_metric_sUnion kK
    (fun _ hU => hU.1) full
  refine ⟨δ,hd,?_⟩
  intro x hx p cp hp
  obtain ⟨U,hU,sub⟩ := small x hx
  exact hU.2 p cp (fun t => sub (hp t))

end LocalPaths


end SquarePeg.BoxWinding
end
