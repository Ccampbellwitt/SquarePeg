import SquarePeg.RunExhaust

/-! Compact convex windows with room for all slides of a comparison. -/
noncomputable section
namespace SquarePeg.Run
open Set Metric

variable {T : Set Plane} {p q : Plane}

def inner (T : Set Plane) (n : ℕ) :=
  closedBall (0 : Plane) (n : ℝ) ∩ ⋂ y ∉ T, {x | 1 / (n + 1 : ℝ) ≤ dist y x}

theorem inner_mem {n : ℕ} {x : Plane} :
    x ∈ inner T n ↔ x ∈ closedBall (0 : Plane) (n : ℝ) ∧ ball x (1 / (n + 1 : ℝ)) ⊆ T := by
  simp only [inner,mem_inter_iff,mem_iInter,mem_setOf_eq]
  refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · exact by_contra fun m => (not_lt.mpr (h _ m)) (mem_ball.mp hy)
  · exact le_of_not_gt fun a => hy (h (mem_ball.mpr a))

theorem inner_compact (T : Set Plane) (n : ℕ) : IsCompact (inner T n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.dist continuous_id))

theorem inner_convex (c : Convex ℝ T) (n : ℕ) : Convex ℝ (inner T n) := by
  intro x hx y hy a b ha hb e
  obtain ⟨x₀,cx⟩ := inner_mem.mp hx
  obtain ⟨y₀,cy⟩ := inner_mem.mp hy
  refine inner_mem.mpr ⟨convex_closedBall _ _ x₀ y₀ ha hb e,?_⟩
  intro z hz
  let v := z - (a • x + b • y)
  have v₀ : ‖v‖ < 1 / (n + 1 : ℝ) := by simpa [v,dist_eq_norm_sub] using mem_ball.mp hz
  have im (u : Plane) : u+v ∈ ball u (1 / (n + 1 : ℝ)) := by
    rwa [mem_ball,dist_eq_norm_sub,add_sub_cancel_left]
  have h := c (cx (im x)) (cy (im y)) ha hb e
  rwa [smul_add,smul_add,add_add_add_comm,← add_smul,e,one_smul,add_sub_cancel] at h

theorem inner_mono (T : Set Plane) : Monotone (inner T) := by
  intro n m h x hx
  have e : (n:ℝ) ≤ m := by exact_mod_cast h
  obtain ⟨a,b⟩ := inner_mem.mp hx
  exact inner_mem.mpr ⟨closedBall_subset_closedBall e a,
    (ball_subset_ball (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right e 1))).trans b⟩

theorem inner_cover (o : IsOpen T) {x : Plane} (hx : x ∈ T) :
    ∃ n, x ∈ interior (inner T n) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hx)
  obtain ⟨n,e⟩ := exists_nat_one_div_lt (half_pos hr)
  obtain ⟨m,a⟩ := exists_nat_gt (dist x 0)
  refine ⟨max n m,mem_interior_iff_mem_nhds.mpr ?_⟩
  have b : 1 / ((max n m : ℕ) + 1 : ℝ) < r/2 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (le_max_left n m)) 1)) e
  filter_upwards [ball_mem_nhds x (half_pos hr),isOpen_ball.mem_nhds (mem_ball.mpr a)] with y hy ay
  refine inner_mem.mpr ⟨mem_closedBall.mpr ((mem_ball.mp ay).le.trans
    (Nat.cast_le.mpr (le_max_right n m))),fun z hz => sub (mem_ball.mpr ?_)⟩
  linarith [dist_triangle z y x,mem_ball.mp hy,mem_ball.mp hz]

theorem windows (o : IsOpen T) (c : Convex ℝ T) (hp : p ∈ T) (hq : q ∈ T)
    {r : Plane → ℝ} {j : Plane → ℤ} (hr : Continuous r)
    (hj : ContinuousOn j {z ∈ T | r z = 0}) :
    ∃ V : ℕ → Window r j p q, (∀ n, (V n).D ⊆ T) ∧ (∀ n, (V n).D ⊆ (V (n+1)).D) ∧
      ∀ K ⊆ T, IsCompact K → ∃ n, K ⊆ interior (V n).D := by
  obtain ⟨m,a⟩ := inner_cover o hp
  obtain ⟨l,b⟩ := inner_cover o hq
  let D := fun n => inner T (n + max m l)
  have mono : Monotone D := (inner_mono T).comp (monotone_id.add monotone_const)
  have sub (n) : D n ⊆ T :=
    fun _ hx => (inner_mem.mp hx).2 (mem_ball_self (by positivity))
  let V : ℕ → Window r j p q := fun n =>
    ⟨D n,inner_compact _ _,inner_convex c _,
      inner_mono T (show m ≤ n + max m l by omega) (interior_subset a),
      inner_mono T (show l ≤ n + max m l by omega) (interior_subset b),
      hr,hj.mono (fun _ h => ⟨sub _ h.1,h.2⟩)⟩
  refine ⟨V,sub,fun n => mono (Nat.le_succ n),?_⟩
  intro K k ck
  apply ck.elim_directed_cover (fun n => interior (D n)) (fun _ => isOpen_interior) _
    (Monotone.directed_le (fun _ _ h => interior_mono (mono h) : Monotone (fun n => interior (D n))))
  intro x hx
  obtain ⟨n,e⟩ := inner_cover o (k hx)
  exact mem_iUnion.mpr ⟨n,interior_mono (inner_mono T (Nat.le_add_right n _)) e⟩

end SquarePeg.Run
