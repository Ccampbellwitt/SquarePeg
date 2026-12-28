import SquarePeg.PairedDepthsCollar
import SquarePeg.PairedDepthsLinked

/-! # A low grid vertex can reach the exterior

If no step decreases the scalar and the vertex is interior to the grid,
its limiting gradient vanishes. Near such a limit the entire column down
to the bottom is below any fixed positive threshold.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

variable {U : Vec → ℝ} {D : Vec → Vec} {n : ℕ} {v : Node} {c : ℝ}

def high (U : Vec → ℝ) (n : ℕ) (c : ℝ) : Finset Node :=
  (box n).filter (fun v => c < U (sample n v))

theorem mem_high : v ∈ high U n c ↔ v ∈ box n ∧ c < U (sample n v) :=
  Finset.mem_filter

theorem high_sub (U : Vec → ℝ) (n : ℕ) (c : ℝ) : high U n c ⊆ box n :=
  Finset.filter_subset _ _

def Drop (U : Vec → ℝ) (n : ℕ) (v : Node) : Prop :=
  ∃ w ∈ box n, Adjoins v w ∧ U (sample n w) < U (sample n v)

theorem interior_step (hv : v ∈ box n) (h : ¬ onEdge n v)
    (i : Axis) {d : ℤ} (dz : d = 1 ∨ d = -1) : move v i d ∈ box n := by
  have ne : ¬(v i = 0 ∨ v i = n) := fun z => h ⟨i,z⟩
  have hi := mem_box.mp hv i
  exact move_mem_box hv (by omega) (by omega)

theorem critical_limit (reg : RegularBox U D)
    {v : ℕ → Node} {x : Vec} (hx : x ∈ domain)
    (hv : ∀ᶠ n in fine, v n ∈ box n)
    (he : ∀ᶠ n in fine, ¬ onEdge n (v n))
    (nd : ∀ᶠ n in fine, ¬ Drop U n (v n))
    (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x)) :
    x 0 = 0 ∧ U x = 0 := by
  apply reg.critical x hx
  intro i
  by_contra nz
  obtain ⟨d,up⟩ := up_of_ne nz
  have dz : -d = 1 ∨ -d = -1 := by have := up.unit; omega
  obtain ⟨n,hn,edge,no,h⟩ := (hv.and (he.and (nd.and (rising_sample reg t up)))).exists
  exact no ⟨_,interior_step hn edge i dz,move_adjoins _ i dz,h.back up.unit⟩


theorem low_column (reg : RegularBox U D) (hc : 0 < c)
    {v : ℕ → Node} {x : Vec} (z : x 0 = 0) (l : U x = 0)
    (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x)) :
    ∀ᶠ n in fine, ∀ w ∈ box n, (∀ i : Axis, i ≠ 0 → w i = v n i) →
      w 0 ≤ v n 0 → w ∉ high U n c := by
  apply fine_all
  intro w
  apply fine_imp
  intro hw
  apply fine_imp
  intro co
  apply fine_imp
  intro le
  have tw : Tendsto (fun n => sample n (w n)) fine (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun _ => (0:ℝ)) fine (𝓝 (x 0)) from by rw [z]; exact tendsto_const_nhds)
        (t.apply_nhds 0)
      · exact (fine_pos.and hw).mono (fun _ a => (sample_mem a.1 a.2 0).1)
      exact le.mono fun n h =>
        div_le_div_of_nonneg_right (Int.cast_le.mpr h) (Nat.cast_nonneg n)
    exact (t.apply_nhds i).congr' (co.mono fun n h => by simp [sample,h i hi])
  have a := (reg.cont.continuousAt.tendsto.comp tw).eventually_lt_const (l.trans_lt hc)
  exact a.mono fun _ h hm => h.not_le (mem_high.mp hm).2.le

theorem fine_low (reg : RegularBox U D) (hc : 0 < c) :
    ∀ᶠ n in fine, Linked (high U n c : Set Node)ᶜ := by
  have local_step : ∀ᶠ n in fine, ∀ v ∈ box n, ¬ onEdge n v →
      Drop U n v ∨ ∀ w ∈ box n, (∀ i : Axis, i ≠ 0 → w i = v i) →
        w 0 ≤ v 0 → w ∉ high U n c := by
    apply fine_all
    intro v
    apply fine_imp
    intro hv
    apply fine_imp
    intro edge
    by_cases h : ∀ᶠ n in fine, Drop U n (v n)
    · exact h.mono fun _ z => Or.inl z
    obtain ⟨x,hx,t⟩ := sample_limit hv
    obtain ⟨z,l⟩ := critical_limit reg hx hv edge
      (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)) t
    exact (low_column reg hc z l t).mono fun _ a => Or.inr a
  filter_upwards [local_step] with n step
  obtain ⟨r,_,ord⟩ := exists_rank (box n) (U ∘ sample n)
  apply linked_low (high_sub U n c) r
  intro v hv low he
  rcases step _ hv he with ⟨w,hw,adj,lt⟩|column
  · left
    refine ⟨w,hw,?_,adj,ord w hw v hv lt⟩
    intro h
    exact low (mem_high.mpr ⟨hv,(mem_high.mp h).2.trans lt⟩)
  exact Or.inr column

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
