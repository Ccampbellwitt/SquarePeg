import SquarePeg.PairedDepthsTerrain
import SquarePeg.PairedDepthsWalls

/-! # Limits of fine grids

A single ultrafilter extending the tails of the natural numbers lets us
pass to limits on several compact sets at once. Each use of the grid
argument needs only one subdivision satisfying finitely many conditions.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

abbrev fine : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem fine_pos : ∀ᶠ n in fine, 0 < n :=
  (eventually_gt_atTop 0).filter_mono (Ultrafilter.of_le _)

theorem fine_choose {α : Type*} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ᶠ n in fine, ∃ v, p n v) :
    ∃ v : ℕ → α, ∀ᶠ n in fine, p n (v n) := by
  have ex (n) : ∃ v, (∃ w, p n w) → p n v := by
    by_cases a : ∃ w, p n w
    · obtain ⟨w,hw⟩ := a
      exact ⟨w,fun _ => hw⟩
    exact ⟨Classical.arbitrary _,fun t => (a t).elim⟩
  choose v hv using ex
  exact ⟨v,h.mono hv⟩

theorem fine_all {α : Type*} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ v : ℕ → α, ∀ᶠ n in fine, p n (v n)) :
    ∀ᶠ n in fine, ∀ v, p n v := by
  by_contra bad
  have hn := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp bad)
  obtain ⟨v,hv⟩ := fine_choose (p := fun n v => ¬ p n v) (hn.mono fun _ => not_forall.mp)
  obtain ⟨_,a,b⟩ := (hv.and (h v)).exists
  exact a b

theorem fine_imp {p q : ℕ → Prop}
    (h : (∀ᶠ n in fine, p n) → ∀ᶠ n in fine, q n) :
    ∀ᶠ n in fine, p n → q n := Ultrafilter.eventually_imp.mpr h

theorem fine_limit {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsCompact s) {v : ℕ → α} (hv : ∀ᶠ n in fine, v n ∈ s) :
    ∃ x ∈ s, Tendsto v fine (𝓝 x) := by
  obtain ⟨x,hx,t⟩ := hs.ultrafilter_le_nhds' ((Ultrafilter.of atTop).map v) hv
  rw [Ultrafilter.coe_map] at t
  exact ⟨x,hx,t⟩

def sample (n : ℕ) (v : Node) : Vec := fun i => (v i : ℝ) / n

variable {n : ℕ} {v : Node} {i : Axis}

theorem sample_mem (hn : 0 < n) (hv : v ∈ box n) : sample n v ∈ domain := by
  intro j
  obtain ⟨a,b⟩ := mem_box.mp hv j
  unfold sample
  exact ⟨div_nonneg (by exact_mod_cast a) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr (by exact_mod_cast b)⟩

theorem sample_zero : sample n v i = 0 → 0 < n → v i = 0 := by
  intro h hn
  have h' : (n:ℝ) ≠ 0 := by positivity
  simpa [sample,h'] using h

theorem sample_one (hn : 0 < n) : sample n v i = 1 ↔ v i = n := by
  rw [sample,div_eq_iff (by positivity : (n:ℝ) ≠ 0),one_mul]
  norm_cast

theorem sample_limit {w : ℕ → Node} (hw : ∀ᶠ n in fine, w n ∈ box n) :
    ∃ x ∈ domain, Tendsto (fun n => sample n (w n)) fine (𝓝 x) :=
  fine_limit domain_compact ((fine_pos.and hw).mono fun _ h => sample_mem h.1 h.2)

theorem mesh_zero (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) fine (𝓝 0) :=
  (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left (Ultrafilter.of_le _)


theorem thin_limit {a b : ℕ → ℝ} {x c : ℝ} (ta : Tendsto a fine (𝓝 x))
    (near : ∀ᶠ n in fine, |b n - a n| ≤ c / n) : Tendsto b fine (𝓝 x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => a n - c/n) fine (𝓝 x) from by simpa using ta.sub (mesh_zero c))
    (show Tendsto (fun n => a n + c/n) fine (𝓝 x) from by simpa using ta.add (mesh_zero c))
  · exact near.mono fun n h => by linarith [(abs_le.mp h).1]
  exact near.mono fun n h => by linarith [(abs_le.mp h).2]

theorem sample_close {w : Node} {d : ℤ} (j : Axis) (h : |w j - v j| ≤ d) :
    |sample n w j - sample n v j| ≤ (d : ℝ) / n := by
  rw [sample,sample,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)

theorem near_limit {a b : ℕ → Node} {x : Vec} {d : ℤ}
    (ta : Tendsto (fun n => sample n (a n)) fine (𝓝 x))
    (near : ∀ᶠ n in fine, ∀ j, |b n j - a n j| ≤ d) :
    Tendsto (fun n => sample n (b n)) fine (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact thin_limit (ta.apply_nhds j) (c := (d:ℝ))
    (near.mono fun _ h => sample_close j (h j))

theorem sample_move (n : ℕ) (v : Node) (i : Axis) (d : ℤ) :
    sample n (move v i d) = change (sample n v) i (sample n v i + d / (n:ℝ)) := by
  funext j
  by_cases e : j = i
  · subst j; simp [change,sample,add_div]
  simp [change,sample,move_ne _ _ e,e]

theorem room_pos {w : ℕ → Node} {x : Vec}
    (t : Tendsto (fun n => sample n (w n)) fine (𝓝 x)) (l : x i < 1) :
    ∀ᶠ n in fine, w n i < n := by
  filter_upwards [fine_pos, (t.apply_nhds i).eventually_lt_const l] with n hn h
  have a := (div_lt_one (by exact_mod_cast hn : (0:ℝ) < n)).mp h
  exact_mod_cast a

theorem room_neg {w : ℕ → Node} {x : Vec}
    (t : Tendsto (fun n => sample n (w n)) fine (𝓝 x)) (l : 0 < x i) :
    ∀ᶠ n in fine, 0 < w n i := by
  filter_upwards [fine_pos, (t.apply_nhds i).eventually_const_lt l] with n hn h
  have a := (lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp h
  rw [zero_mul] at a
  exact_mod_cast a

theorem at_first {w : ℕ → Node} {x : Vec}
    (t : Tendsto (fun n => sample n (w n)) fine (𝓝 x))
    (h : ∀ᶠ n in fine, w n i = 0) : x i = 0 := by
  exact tendsto_nhds_unique (t.apply_nhds i) (tendsto_const_nhds.congr'
    (h.mono fun n e => by simp [sample,e]))

theorem at_last {w : ℕ → Node} {x : Vec}
    (t : Tendsto (fun n => sample n (w n)) fine (𝓝 x))
    (h : ∀ᶠ n in fine, w n i = n) : x i = 1 := by
  exact tendsto_nhds_unique (t.apply_nhds i) (tendsto_const_nhds.congr'
    ((fine_pos.and h).mono fun _ e => ((sample_one e.1).mpr e.2).symm))

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
