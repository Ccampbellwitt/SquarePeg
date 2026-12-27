import SquarePeg.TurnIndex

/-!
# A four-dimensional Stokes identity for the angular index

A small box either has zero defect flux on every face or admits one
potential for all test increments. In either case its angular form is a
coboundary on that box. No agreement between potentials on different
boxes is required. The common three-dimensional face values cancel
directly when summing the resulting conservation law.
-/

noncomputable section
namespace SquarePeg.TurnIndex
open Real Grid Filter
open scoped unitInterval

private def Quiet (U : Set Value) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, flux a b c d = 0

private def Potential (U : Set Value) : Prop :=
  ∃ L : Value → ℝ, ∀ a ∈ U, ∀ b ∈ U, step a b = L b - L a

section Local
open Set Metric

/-- At a nonzero test value the repeated-vertex curl identity gives
a single potential valid on all ordered pairs in one neighborhood. -/
private lemma potential_near {z : ℂ} (hz : z ≠ 0) :
    ∃ U : Set Value, IsOpen U ∧ Potential U ∧ ∀ a : Value, a.2 = z → a ∈ U := by
  obtain ⟨r,hr,hc⟩ := delta_curl hz
  let U : Set Value := {a | a.2 ≠ 0 ∧ a.2 ∈ ball z r}
  have ho : IsOpen U := (isOpen_ne.preimage continuous_snd).inter
    (isOpen_ball.preimage continuous_snd)
  have he : Potential U := by
    refine ⟨fun a => delta z a.2 / (2 * π), fun a ha b hb => ?_⟩
    have e := hc z a.2 z b.2 (mem_ball_self hr) ha.2 (mem_ball_self hr) hb.2
    have self : delta z z = 0 := by simp [delta]
    rw [self, sub_zero, sub_eq_zero] at e
    rw [step, if_neg (not_or.mpr ⟨ha.1,hb.1⟩), e, sub_div]
  exact ⟨U,ho,he,fun a h =>
    ⟨fun e => hz (h.symm.trans e), by rw [h]; exact mem_ball_self hr⟩⟩

/-- One uniform radius controls both alternatives. Each potential
chart used by the cover contains the image of an actual defect zero. -/
private lemma uniform_gate {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Value} (cf : Continuous F)
    (ok : ∀ x, (F x).1 = 0 → (F x).2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∃ U : Set Value,
      (∀ y : X, dist y x < δ → F y ∈ U) ∧
        (Quiet U ∨ Potential U ∧ ∃ y, F y ∈ U ∧ (F y).1 = 0) := by
  let cover : Set (Set X) := {V | IsOpen V ∧ ∃ U : Set Value,
    MapsTo F V U ∧ (Quiet U ∨ Potential U ∧ ∃ y, F y ∈ U ∧ (F y).1 = 0)}
  have full : (univ : Set X) ⊆ ⋃₀ cover := by
    intro x _
    by_cases hx : (F x).1 = 0
    · obtain ⟨U,ho,hp,hu⟩ := potential_near (ok x hx)
      exact mem_sUnion.mpr ⟨F ⁻¹' U, ⟨ho.preimage cf,
        U, fun _ h => h, Or.inr ⟨hp,x,hu _ rfl,hx⟩⟩, hu _ rfl⟩
    · obtain ⟨r,hr,hc⟩ := delta_curl hx
      let U : Set Value := {v | v.1 ∈ ball (F x).1 r}
      have ho : IsOpen U := isOpen_ball.preimage continuous_fst
      have hq : Quiet U := by
        intro a ha b hb c hc' d hd
        unfold flux faceChange
        rw [hc _ _ _ _ ha hb hc' hd, zero_div]
      exact mem_sUnion.mpr ⟨F ⁻¹' U, ⟨ho.preimage cf, U, fun _ h => h, Or.inl hq⟩,
        mem_ball_self hr⟩
  obtain ⟨δ,hδ,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hV => hV.1) full
  refine ⟨δ,hδ,fun x => ?_⟩
  obtain ⟨V,hV,sub⟩ := small x (mem_univ x)
  obtain ⟨U,hm,hU⟩ := hV.2
  exact ⟨U,fun _ hy => hm (sub hy),hU⟩

end Local

/-! ## Local algebra -/

private abbrev Box := Bool → Bool → Bool → Value
private abbrev Tesseract := Bool → Box
private abbrev FaceWeight := Value → Value → Value → Value → ℝ

private def block (p : Box) : ℝ :=
  form step (p false false false) (p true false false)
    (p false true false) (p true true false)
    (p false false true) (p true false true)
    (p false true true) (p true true true)

/-- Alternating sum of opposite-face differences in three dimensions. -/
private def boundary₃ (w : FaceWeight) (p : Box) : ℝ :=
  (w (p true false false) (p true true false) (p true false true) (p true true true) -
   w (p false false false) (p false true false) (p false false true) (p false true true)) -
  (w (p false true false) (p true true false) (p false true true) (p true true true) -
   w (p false false false) (p true false false) (p false false true) (p true false true)) +
  (w (p false false true) (p true false true) (p false true true) (p true true true) -
   w (p false false false) (p true false false) (p false true false) (p true true false))

private def boundary₄ (v : Box → ℝ) (p : Tesseract) : ℝ :=
  (v (p true) - v (p false)) -
  (v (fun i j k => p i true j k) - v (fun i j k => p i false j k)) +
  (v (fun i j k => p i j true k) - v (fun i j k => p i j false k)) -
  (v (fun i j k => p i j k true) - v (fun i j k => p i j k false))

private lemma flux_closed (p : Box) : boundary₃ flux p = 0 := by
  unfold boundary₃ flux faceChange
  ring

set_option maxHeartbeats 800000 in
private lemma boundary_boundary (w : FaceWeight) (p : Tesseract) :
    boundary₄ (boundary₃ w) p = 0 := by
  unfold boundary₄ boundary₃
  abel

private lemma block_quiet {U : Set Value} (hq : Quiet U) (p : Box)
    (hp : ∀ i j k, p i j k ∈ U) : block p = 0 := by
  unfold block form
  have z (a b c d e f g h i j k l : Bool) :
      flux (p a b c) (p d e f) (p g h i) (p j k l) = 0 :=
    hq _ (hp _ _ _) _ (hp _ _ _) _ (hp _ _ _) _ (hp _ _ _)
  simp only [z, mul_zero, sub_zero, add_zero]

/-- The product rule. The terms with the potential at the initial
vertex are exactly that potential times the closed defect flux. -/
private lemma block_potential {U : Set Value} {L : Value → ℝ}
    (hl : ∀ a ∈ U, ∀ b ∈ U, step a b = L b - L a) (p : Box)
    (hp : ∀ i j k, p i j k ∈ U) :
    block p = boundary₃ (fun a b c d => L a * flux a b c d) p := by
  have e (i j k : Bool) :
      step (p false false false) (p i j k) = L (p i j k) - L (p false false false) :=
    hl _ (hp _ _ _) _ (hp _ _ _)
  suffices h : block p + L (p false false false) * boundary₃ flux p =
      boundary₃ (fun a b c d => L a * flux a b c d) p by
    simpa only [flux_closed, mul_zero, add_zero] using h
  simp only [block, form, e, boundary₃]
  ring

private lemma box_closed {U : Set Value} (ok : Quiet U ∨ Potential U)
    (p : Tesseract) (hp : ∀ i j k l, p i j k l ∈ U) : boundary₄ block p = 0 := by
  have h : ∃ w : FaceWeight, ∀ q : Box, (∀ i j k, q i j k ∈ U) →
      block q = boundary₃ w q := by
    rcases ok with hq | ⟨L,hl⟩
    · refine ⟨fun _ _ _ _ => 0, fun q hq' => ?_⟩
      simp only [block_quiet hq q hq', boundary₃, sub_zero, add_zero]
    · exact ⟨fun a b c d => L a * flux a b c d, block_potential hl⟩
  obtain ⟨w,hw⟩ := h
  have t (b : Bool) := hw (p b) (hp b)
  have x (b : Bool) := hw (fun i j k => p i b j k) (fun i j k => hp i b j k)
  have y (b : Bool) := hw (fun i j k => p i j b k) (fun i j k => hp i j b k)
  have z (b : Bool) := hw (fun i j k => p i j k b) (fun i j k => hp i j k b)
  unfold boundary₄
  rw [t true, t false, x true, x false, y true, y false, z true, z false]
  exact boundary_boundary w p

/-! ## Telescoping along each of the four axes -/

open Finset

private abbrev Field4 := ℕ → ℕ → ℕ → ℕ → ℝ

private def sum4 (n : ℕ) (A : Field4) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n, A i j k l

private lemma balance {n : ℕ} (A B C D : Field4)
    (h : ∀ i j k l, i < n → j < n → k < n → l < n →
      A i j k l - B i j k l + C i j k l - D i j k l = 0) :
    sum4 n A - sum4 n B + sum4 n C - sum4 n D = 0 := by
  have hs : (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n,
      (A i j k l - B i j k l + C i j k l - D i j k l)) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj =>
      sum_eq_zero fun k hk => sum_eq_zero fun l hl =>
        h i j k l (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp hl)
  simpa only [sum4, sum_add_distrib, sum_sub_distrib] using hs

private lemma axis₂ (n : ℕ) (A : Field4) :
    sum4 n (fun i j k l => A j i k l) = sum4 n A := by
  unfold sum4
  rw [sum_comm]

private lemma axis₃ (n : ℕ) (A : Field4) :
    sum4 n (fun i j k l => A k i j l) = sum4 n A := by
  refine Eq.trans ?_ (axis₂ n A)
  unfold sum4
  exact sum_congr rfl fun _ _ => sum_comm

private lemma axis₄ (n : ℕ) (A : Field4) :
    sum4 n (fun i j k l => A l i j k) = sum4 n A := by
  refine Eq.trans ?_ (axis₃ n A)
  unfold sum4
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- Difference of the two opposite facets, with the normal index first. -/
private def increment (G : I → Cube → Value) (n : ℕ) : Field4 := fun i j k l =>
  entry step (G (node n (i+1))) n j k l - entry step (G (node n i)) n j k l

private lemma telescope (G : I → Cube → Value) {n : ℕ} (hn : 0 < n) :
    sum4 n (increment G n) = index (G 1) n - index (G 0) n := by
  simpa only [sum4, increment, index, total, sum_sub_distrib, node_last hn, node_zero]
    using sum_range_sub (fun i => index (G (node n i)) n) n

private def sideY (H : Hyper → Value) (y : I) (p : Cube) :=
  H (p.1,p.2.1,y,p.2.2)

private def sideZ (H : Hyper → Value) (z : I) (p : Cube) :=
  H (p.1,p.2.1,p.2.2,z)

private def pick (n i : ℕ) (b : Bool) : I := if b then node n (i+1) else node n i

private def box4 (H : Hyper → Value) (n i j k l : ℕ) : Tesseract := fun a b c d =>
  H (pick n i a, pick n j b, pick n k c, pick n l d)

/-- Identify each signed facet with an entry in the corresponding slice.
The order of the three remaining coordinates is unchanged. -/
private lemma facets (H : Hyper → Value) (n i j k l : ℕ) :
    boundary₄ block (box4 H n i j k l) =
      increment (slice H) n i j k l - increment (wall H) n j i k l +
      increment (sideY H) n k i j l - increment (sideZ H) n l i j k := rfl

private lemma box_sum (H : Hyper → Value) {n : ℕ} (hn : 0 < n)
    (h : ∀ i j k l, i < n → j < n → k < n → l < n →
      boundary₄ block (box4 H n i j k l) = 0) :
    (index (slice H 1) n - index (slice H 0) n) -
    (index (wall H 1) n - index (wall H 0) n) +
    (index (sideY H 1) n - index (sideY H 0) n) -
    (index (sideZ H 1) n - index (sideZ H 0) n) = 0 := by
  have e := balance (n := n) (increment (slice H) n)
    (fun i j k l => increment (wall H) n j i k l)
    (fun i j k l => increment (sideY H) n k i j l)
    (fun i j k l => increment (sideZ H) n l i j k)
    (fun i j k l hi hj hk hl => (facets H n i j k l).symm.trans (h i j k l hi hj hk hl))
  rw [axis₂ n (increment (wall H) n), axis₃ n (increment (sideY H) n),
    axis₄ n (increment (sideZ H) n), telescope (slice H) hn, telescope (wall H) hn,
    telescope (sideY H) hn, telescope (sideZ H) hn] at e
  exact e

/-! ## Sampling and vanishing of side terms -/

private lemma near_pick {n i : ℕ} {δ : ℝ} (hn : 0 < n) (small : 1 / (n : ℝ) < δ)
    (hi : i < n) (b : Bool) : dist (pick n i b) (node n i) < δ := by
  cases b
  · have hδ : 0 < δ := lt_trans (by positivity) small
    simp [pick,hδ]
  · change dist (node n (i+1)) (node n i) < δ
    rw [node_step hn hi]
    exact small

/-- With no defect zero, the angular index eventually vanishes.
No restriction on the test is needed in this case. -/
theorem index_zero_of_avoid {G : Cube → Value} (cg : Continuous G)
    (hz : ∀ x, (G x).1 ≠ 0) : ∀ᶠ n : ℕ in atTop, index G n = 0 := by
  obtain ⟨δ,hδ,gate⟩ := uniform_gate cg (fun x h => (hz x h).elim)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn small
  unfold index total
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => sum_eq_zero fun k hk => ?_
  obtain ⟨U,hu,ok⟩ := gate (point n i j k)
  have q : Quiet U := by
    rcases ok with q | ⟨_,x,_,hx⟩
    · exact q
    · exact (hz x hx).elim
  let p : Box := fun a b c => G (pick n i a, pick n j b, pick n k c)
  change block p = 0
  apply block_quiet q
  intro a b c
  exact hu (pick n i a, pick n j b, pick n k c)
    (max_lt (near_pick hn small (mem_range.mp hi) a)
      (max_lt (near_pick hn small (mem_range.mp hj) b)
        (near_pick hn small (mem_range.mp hk) c)))

private lemma all_faces {H : Hyper → Value} (ch : Continuous H)
    (hs : ∀ t, Safe (slice H t)) :
    ∀ᶠ n : ℕ in atTop, ∀ i j k l, i < n → j < n → k < n → l < n →
      boundary₄ block (box4 H n i j k l) = 0 := by
  obtain ⟨δ,hδ,gate⟩ := uniform_gate ch (fun x hx => (hs x.1 x.2 hx).1)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn small
  intro i j k l hi hj hk hl
  obtain ⟨U,hu,ok⟩ := gate (node n i, node n j, node n k, node n l)
  apply box_closed (ok.imp_right And.left)
  intro a b c d
  exact hu (pick n i a, pick n j b, pick n k c, pick n l d)
    (max_lt (near_pick hn small hi a)
      (max_lt (near_pick hn small hj b)
        (max_lt (near_pick hn small hk c) (near_pick hn small hl d))))

/-- Discrete angular Stokes identity, valid on every sufficiently fine grid.
Safety excludes defect zeros on the four y/z faces and keeps the test
nonzero at every defect zero, including the initial and final slices. -/
theorem homotopy {H : Hyper → Value} (ch : Continuous H)
    (hs : ∀ t, Safe (slice H t)) :
    ∀ᶠ n : ℕ in atTop, index (slice H 1) n - index (slice H 0) n =
      index (wall H 1) n - index (wall H 0) n := by
  have cy (t : I) : Continuous (sideY H t) := by unfold sideY; fun_prop
  have cz (t : I) : Continuous (sideZ H t) := by unfold sideZ; fun_prop
  have y0 := index_zero_of_avoid (cy 0)
    (fun p e => (hs p.1 (p.2.1,0,p.2.2) e).2.1 rfl)
  have y1 := index_zero_of_avoid (cy 1)
    (fun p e => (hs p.1 (p.2.1,1,p.2.2) e).2.2.1 rfl)
  have z0 := index_zero_of_avoid (cz 0)
    (fun p e => (hs p.1 (p.2.1,p.2.2,0) e).2.2.2.1 rfl)
  have z1 := index_zero_of_avoid (cz 1)
    (fun p e => (hs p.1 (p.2.1,p.2.2,1) e).2.2.2.2 rfl)
  filter_upwards [eventually_gt_atTop (0 : ℕ), all_faces ch hs,
    y0,y1,z0,z1] with n hn cells hy₀ hy₁ hz₀ hz₁
  have e := box_sum H hn cells
  rw [hy₀, hy₁, hz₀, hz₁, sub_self, add_zero, sub_zero] at e
  exact sub_eq_zero.mp e

end SquarePeg.TurnIndex
end
