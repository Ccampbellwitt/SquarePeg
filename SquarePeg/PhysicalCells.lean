import SquarePeg.PhysicalWinding
import SquarePeg.BoxWinding

/-! On fine meshes use the original pair of residuals and arbitrary
approximate weights agreeing locally at the joint zeros.
The planar mesh and the marking mesh can have the same size. -/
noncomputable section
namespace SquarePeg.PhysicalCells
open Set Filter Real Metric Grid DiagonalMeans FoldTransport
  PhysicalSideIndex PhysicalWinding LocalDegree
open scoped unitInterval Topology Classical

def raw (D : Collar) (x : Window) : ℂ := ⟨D.f x,D.g x⟩

theorem continuous_raw (D : Collar) : Continuous (raw D) := by
  have c : Continuous (fun x => (D.f x : ℂ) + (D.g x : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp D.cf).add
      ((Complex.continuous_ofReal.comp D.cg).mul continuous_const)
  exact c.congr fun x => Complex.re_add_im (raw D x)

def cell (D : Collar) (n j k : ℕ) : ℝ :=
  faceCurl (fun p => raw D p.2) n 0 j k

def grid (D : Collar) (a : Window → ℤ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
    (a (node n j,node n k) : ℝ) * cell D n j k

private def Good (P : ℕ → Window → Window → Window → Window → Prop) (U : Set Window) :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ n : ℕ, 0 < n → dist b a = 1 / (n:ℝ) →
    P n a b c d

private theorem fine (P : ℕ → Window → Window → Window → Window → Prop)
    (localP : ∀ x, ∃ U ∈ 𝓝 x, Good P U) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, i < n → j < n →
      P n (node n i,node n j) (node n (i+1),node n j)
        (node n i,node n (j+1)) (node n (i+1),node n (j+1)) := by
  let cover := {U : Set Window | IsOpen U ∧ Good P U}
  have full : (univ : Set Window) ⊆ ⋃₀ cover := by
    intro x _
    obtain ⟨S,hS,h⟩ := localP x
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hS
    exact mem_sUnion.mpr ⟨ball x r,⟨isOpen_ball,fun a ha b hb c hc d hd =>
      h a (sub ha) b (sub hb) c (sub hc) d (sub hd)⟩,mem_ball_self hr⟩
  obtain ⟨ε,hε,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hU => hU.1) full
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn h
  intro i j hi hj
  obtain ⟨U,u,sub⟩ := small (node n i,node n j) (mem_univ _)
  have si : dist (node n (i+1)) (node n i) < ε := by rw [node_step hn hi]; exact h
  have sj : dist (node n (j+1)) (node n j) < ε := by rw [node_step hn hj]; exact h
  have same (t : I) : dist t t < ε := by simp [hε]
  have step : dist (node n (i+1),node n j) (node n i,node n j) = 1 / (n:ℝ) := by
    change max (dist (node n (i+1)) (node n i)) (dist (node n j) (node n j)) = _
    rw [dist_self,max_eq_left dist_nonneg,node_step hn hi]
  have near (a b : I) (p : dist a (node n i) < ε) (q : dist b (node n j) < ε) :
      (a,b) ∈ U := by
    apply sub
    change max (dist a (node n i)) (dist b (node n j)) < ε
    exact max_lt p q
  exact u.2 _ (sub (mem_ball_self hε))
    _ (near _ _ si (same _)) _ (near _ _ (same _) sj) _ (near _ _ si sj) n hn step

private theorem quiet {F : Window → ℂ} (c : Continuous F) {x : Window} (e : F x ≠ 0) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ∀ r ∈ U, ∀ d ∈ U,
      faceChange (F a) (F b) (F r) (F d) = 0 := by
  obtain ⟨ε,hε,u⟩ := delta_curl e
  exact ⟨F ⁻¹' ball (F x) ε,(isOpen_ball.preimage c).mem_nhds (mem_ball_self hε),
    fun a ha b hb r hr d hd => u _ _ _ _ ha hb hr hd⟩

variable {D : Collar}

theorem local_cells {P : Window → Prop}
    (h : ∀ z : Kept D, D.g z.val.val = 0 → ∀ᶠ x in 𝓝 z.val.val, P x) :
    ∀ᶠ n : ℕ in atTop, ∀ j k, j < n → k < n → cell D n j k ≠ 0 → P (node n j,node n k) := by
  apply fine (fun _ a b c d =>
    faceChange (raw D a) (raw D b) (raw D c) (raw D d) ≠ 0 → P a)
  intro x
  by_cases e : raw D x = 0
  · have f : D.f x = 0 := congrArg Complex.re e
    have g : D.g x = 0 := congrArg Complex.im e
    exact ⟨{y | P y},h ⟨⟨x,f⟩,g.ge⟩ g,fun _ ha _ _ _ _ _ _ _ _ _ _ => ha⟩
  obtain ⟨U,u,q⟩ := quiet (continuous_raw D) e
  exact ⟨U,u,fun a ha b hb c hc d hd _ _ _ ne => (ne (q a ha b hb c hc d hd)).elim⟩

variable {L : Label D} {k : ℤ} (B : Gate L k)

/-- The modified pair agrees with the original on a neighborhood
of each zero it keeps. -/
theorem unchanged {x : Window} (e : B.pair x = 0) :
    ∀ᶠ y in 𝓝 x, B.pair y = raw D y := by
  obtain ⟨f,g,m⟩ := (B.joint_zero x).mp e
  have b : B.b x = 1 := (B.sign ⟨⟨x,f⟩,g.ge⟩).trans (if_pos m)
  have p : D.g x < B.b x := by rw [g,b]; norm_num
  filter_upwards [(isOpen_lt D.cg B.cont).mem_nhds p] with y hy
  exact Complex.ext rfl (min_eq_left (le_of_lt hy))


def Correct (L : Label D) (a : ℕ → Window → ℤ) :=
  ∀ z : Kept D, D.g z.val.val = 0 → ∃ ε > (0 : ℝ),
    ∀ x : Window, dist x z.val.val < ε → ∀ n : ℕ, 0 < n → 1 / (n:ℝ) < ε → a n x = L.m z

variable {a : ℕ → Window → ℤ}

private theorem near_zero (h : Correct L a) (z : Kept D) (g : D.g z.val.val = 0) :
    ∃ U ∈ 𝓝 z.val.val, ∀ p ∈ U, ∀ q ∈ U, ∀ n : ℕ, 0 < n →
      dist q p = 1 / (n:ℝ) → a n p = L.m z := by
  obtain ⟨ε,e,b⟩ := h z g
  refine ⟨ball z.val.val (ε/2),ball_mem_nhds _ (half_pos e),?_⟩
  intro p hp q hq n hn step
  have r := mem_ball.mp hp
  have s := mem_ball.mp hq
  apply b p (by linarith) n hn
  rw [← step]
  linarith [dist_triangle_right q p z.val.val]

theorem gated_cells (atZeros : Correct L a) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, i < n → j < n →
      faceCurl (fun p => B.pair p.2) n 0 i j =
      if a n (node n i,node n j) = k then cell D n i j else 0 := by
  apply fine (fun n x y r s =>
    faceChange (B.pair x) (B.pair y) (B.pair r) (B.pair s) =
    if a n x = k then faceChange (raw D x) (raw D y) (raw D r) (raw D s) else 0)
  intro x
  by_cases e : B.pair x = 0
  · obtain ⟨f,g,m⟩ := (B.joint_zero _).mp e
    obtain ⟨U,u,t⟩ := near_zero atZeros ⟨⟨x,f⟩,g.ge⟩ g
    refine ⟨U ∩ {y | B.pair y = raw D y},inter_mem u (unchanged B e),?_⟩
    intro p hp q hq r hr s hs n hn step
    have i : a n p = k := (t p hp.1 q hq.1 n hn step).trans m
    rw [if_pos i,show B.pair p = raw D p from hp.2,show B.pair q = raw D q from hq.2,
      show B.pair r = raw D r from hr.2,show B.pair s = raw D s from hs.2]
  obtain ⟨U,u,q⟩ := quiet B.continuous e
  by_cases r : raw D x = 0
  · have f : D.f x = 0 := congrArg Complex.re r
    have g : D.g x = 0 := congrArg Complex.im r
    let z : Kept D := ⟨⟨x,f⟩,g.ge⟩
    have ne : L.m z ≠ k := fun m => e ((B.joint_zero x).mpr ⟨f,g,m⟩)
    obtain ⟨V,v,t⟩ := near_zero atZeros z g
    refine ⟨U ∩ V,inter_mem u v,?_⟩
    intro p hp b hb c hc d hd n hn step
    rw [q p hp.1 b hb.1 c hc.1 d hd.1,t p hp.2 b hb.2 n hn step,if_neg ne]
  obtain ⟨V,v,t⟩ := quiet (continuous_raw D) r
  refine ⟨U ∩ V,inter_mem u v,?_⟩
  intro p hp b hb c hc d hd n hn step
  rw [q p hp.1 b hb.1 c hc.1 d hd.1,t p hp.2 b hb.2 c hc.2 d hd.2]
  simp

theorem gated_total (nk : k ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      faceCurl (fun p => B.pair p.2) n 0 i j = circulation B.pair := by
  let G : Cube → ℂ := fun p => B.pair p.2
  have c : Continuous G := B.continuous.comp continuous_snd
  have good (p : Cube) (e : G p = 0) : Inside p.2 := by
    obtain ⟨f,g,m⟩ := (B.joint_zero p.2).mp e
    let z : Kept D := ⟨⟨p.2,f⟩,g.ge⟩
    exact ⟨fun h => nk (m.symm.trans (L.walls z (.inl h))),
      fun h => nk (m.symm.trans (L.walls z (.inr h))),
      fun h => (D.bottom z.val h).ne g,
      fun h => nk (m.symm.trans (L.rim z h g))⟩
  filter_upwards [BoxWinding.initial_sum c good,eventually_gt_atTop (0:ℕ)] with n h hn
  exact (initial_face_sum G hn).trans h

private theorem covered (h : Correct L a) (s : Finset ℤ)
    (all : ∀ z, L.m z ≠ 0 → L.m z ∈ s) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, i < n → j < n → cell D n i j ≠ 0 →
      a n (node n i,node n j) ≠ 0 → a n (node n i,node n j) ∈ s := by
  apply fine (fun n p q r t =>
    faceChange (raw D p) (raw D q) (raw D r) (raw D t) ≠ 0 → a n p ≠ 0 → a n p ∈ s)
  intro x
  by_cases e : raw D x = 0
  · have f : D.f x = 0 := congrArg Complex.re e
    have g : D.g x = 0 := congrArg Complex.im e
    let z : Kept D := ⟨⟨x,f⟩,g.ge⟩
    obtain ⟨U,u,v⟩ := near_zero h z g
    refine ⟨U,u,?_⟩
    intro p hp q hq r hr t ht n hn step _
    rw [v p hp q hq n hn step]
    exact all z
  obtain ⟨U,u,q⟩ := quiet (continuous_raw D) e
  exact ⟨U,u,fun a ha b hb c hc d hd _ _ _ ne => (ne (q a ha b hb c hc d hd)).elim⟩


private theorem collect (s : Finset ℤ) (w : ℤ) (r : ℝ)
    (h : r ≠ 0 → w ≠ 0 → w ∈ s) :
    (w : ℝ) * r = ∑ k ∈ s, (k : ℝ) * (if w = k then r else 0) := by
  by_cases e : r = 0
  · simp [e]
  by_cases a : w = 0
  · subst w
    rw [Int.cast_zero,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases eq : (0:ℤ) = k
    · subst k; simp
    simp [eq]
  rw [Finset.sum_eq_single_of_mem w (h e a)]
  · rw [if_pos rfl]
  intro k _ ne
  rw [if_neg (Ne.symm ne),mul_zero]

/-- The two residuals are sampled without the localizing gates. The
integer samples may vary at every mesh size, subject only to agreement
with the physical multiplicity near the joint zeros. -/
theorem physical_cells (L : Label D) (a : ℕ → Window → ℤ)
    (atZeros : ∀ z : Kept D, D.g z.val.val = 0 → ∃ ε > (0 : ℝ),
      ∀ x : Window, dist x z.val.val < ε → ∀ n : ℕ, 0 < n → 1 / (n:ℝ) < ε → a n x = L.m z) :
    ∀ᶠ n : ℕ in atTop, grid D (a n) n = 2 * π * (L.index : ℝ) := by
  let B : ∀ k, Gate L k := fun k => Classical.choice (exists_gate L k)
  obtain ⟨s,nz,all,total⟩ := weighted_winding L B
  have h : Correct L a := atZeros
  let b (n : ℕ) (k : ℤ) (i j : ℕ) :=
    if a n (node n i,node n j) = k then cell D n i j else 0
  have layers : ∀ᶠ n : ℕ in atTop, ∀ k ∈ s,
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, b n k i j = circulation (B k).pair := by
    apply (eventually_all_finset _).mpr
    intro k hk
    have ne : k ≠ 0 := by rintro rfl; exact nz hk
    filter_upwards [gated_cells (B k) h,gated_total (B k) ne] with n c q
    rw [← q]
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    exact (c i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).symm
  filter_upwards [covered h s all,layers] with n ok sum
  rw [← total]
  calc
    grid D (a n) n =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ s, (k:ℝ) * b n k i j := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact collect s _ _ (ok i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
    _ = ∑ k ∈ s, (k:ℝ) * circulation (B k).pair := by
      simp_rw [show ∀ i, (∑ j ∈ Finset.range n, ∑ k ∈ s, (k:ℝ) * b n k i j) =
        ∑ k ∈ s, ∑ j ∈ Finset.range n, (k:ℝ) * b n k i j from fun i => Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [← sum k hk,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

end SquarePeg.PhysicalCells
