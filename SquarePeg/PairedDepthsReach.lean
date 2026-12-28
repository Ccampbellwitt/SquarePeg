import SquarePeg.PairedDepthsComponent
import SquarePeg.PairedDepthsBoxFailure

/-!
# A component near a strictly high limit

Two grid vertices tending to the same strictly high limit are joined
inside the superlevel set. All vertices in their coordinate rectangle
also tend to that limit. No comparison to a continuous interpolant is
needed.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

def rectangleOf (v w z : Node) : Prop :=
  ∀ i, min (v i) (w i) ≤ z i ∧ z i ≤ max (v i) (w i)

theorem rectangle_mem {n : ℕ} {v w z : Node}
    (a : v ∈ box n) (b : w ∈ box n) (h : rectangleOf v w z) : z ∈ box n := by
  apply mem_box.mpr
  intro i
  have l := mem_box.mp a i
  have r := mem_box.mp b i
  have d := h i
  omega

theorem rectangle_limit {v w z : ℕ → Node} {x : Vec}
    (a : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (b : Tendsto (fun n => sample n (w n)) fine (𝓝 x))
    (h : ∀ᶠ n in fine, rectangleOf (v n) (w n) (z n)) :
    Tendsto (fun n => sample n (z n)) fine (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have l := (a.apply_nhds i).min (b.apply_nhds i)
  have u := (a.apply_nhds i).max (b.apply_nhds i)
  rw [min_self] at l
  rw [max_self] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [h] with n d
    have r := d i
    rcases min_le_iff.mp r.1 with e|e
    · exact min_le_of_left_le (div_le_div_of_nonneg_right (Int.cast_le.mpr e) (Nat.cast_nonneg n))
    exact min_le_of_right_le (div_le_div_of_nonneg_right (Int.cast_le.mpr e) (Nat.cast_nonneg n))
  filter_upwards [h] with n d
  have r := d i
  rcases le_max_iff.mp r.2 with e|e
  · exact le_max_of_le_left (div_le_div_of_nonneg_right (Int.cast_le.mpr e) (Nat.cast_nonneg n))
  exact le_max_of_le_right (div_le_div_of_nonneg_right (Int.cast_le.mpr e) (Nat.cast_nonneg n))

variable {U : Vec → ℝ} {c : ℝ} {x : Vec} {v w q : ℕ → Node}

theorem fine_connects (cu : Continuous U)
    (hv : ∀ᶠ n in fine, v n ∈ box n) (hw : ∀ᶠ n in fine, w n ∈ box n)
    (a : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (b : Tendsto (fun n => sample n (w n)) fine (𝓝 x)) (p : c < U x) :
    ∀ᶠ n in fine, Connects (high U n c) (v n) (w n) := by
  have r : ∀ᶠ n in fine, ∀ z, rectangleOf (v n) (w n) z → z ∈ high U n c := by
    apply fine_all
    intro z
    apply fine_imp
    intro h
    have t := rectangle_limit a b h
    filter_upwards [hv,hw,h,(cu.continuousAt.tendsto.comp t).eventually_const_lt p]
      with n a' b' hz l
    exact mem_high.mpr ⟨rectangle_mem a' b' hz,l⟩
  exact r.mono fun _ h => connects_rect _ _ h

theorem fine_basin (cu : Continuous U)
    (hv : ∀ᶠ n in fine, v n ∈ basin (high U n c) (q n))
    (hw : ∀ᶠ n in fine, w n ∈ box n)
    (a : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (b : Tendsto (fun n => sample n (w n)) fine (𝓝 x)) (p : c < U x) :
    ∀ᶠ n in fine, w n ∈ basin (high U n c) (q n) := by
  have d := hv.mono fun _ h => high_sub U _ _ (basin_sub _ _ h)
  filter_upwards [hv,fine_connects cu d hw a b p] with _ h k
  exact mem_basin.mpr ((mem_basin.mp h).trans k)


def liftNode (k : ℕ) (w : Node) : Node :=
  fun i => if i = 0 then (k:ℤ) else w i

theorem lift_in_box {n k : ℕ} {a : Node} (h : a ∈ box n) (hk : k ≤ n) :
    liftNode k a ∈ box n := by
  apply mem_box.mpr
  intro i
  by_cases hi : i = 0
  · simp [liftNode,hi,hk]
  simpa [liftNode,hi] using mem_box.mp h i

theorem lift_top {n : ℕ} {a : Node} (h : a ∈ face n) : liftNode n a = a := by
  funext i
  by_cases hi : i = 0 <;> simp [hi,liftNode,(mem_wall.mp h).2]

theorem sample_lift (n k : ℕ) (a : Node) :
    sample n (liftNode k a) = layer n (k/n : ℝ) a := by
  funext i
  by_cases hi : i = 0 <;> simp [layer,change,sample,liftNode,hi]

def patch (n : ℕ) (m : Vec → ℝ) (X : Finset Node) (k : ℕ) :=
  (face n).filter (fun a => 0 < m (sample n (liftNode k a)) ∧ liftNode k a ∈ X)

theorem mem_patch {n k : ℕ} {a : Node} {m : Vec → ℝ} {X : Finset Node} :
    a ∈ patch n m X k ↔ a ∈ face n ∧
      0 < m (sample n (liftNode k a)) ∧ liftNode k a ∈ X := Finset.mem_filter

theorem patch_top {n : ℕ} {m : Vec → ℝ} {X : Finset Node} (hn : 0 < n) :
    patch n m X n = mask n 1 m ∩ X := by
  ext a
  rw [mem_patch,Finset.mem_inter,top_mask hn]
  by_cases h : a ∈ face n
  · simp [lift_top h,h]
  simp [h]

theorem patch_bottom {n : ℕ} {m : Vec → ℝ} {D : Vec → Vec} (sel : Selected D m)
    (X : Finset Node) (hn : 0 < n) : patch n m X 0 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a h
  obtain ⟨ha,p,_⟩ := mem_patch.mp h
  have d := (sel.inside _ (sample_mem hn
    (lift_in_box (mem_wall.mp ha).1 (Nat.zero_le n))) p.le).1
  simp [sample,liftNode] at d

theorem lift_limit {t : ℕ → ℕ} {s : ℝ}
    (a : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (tt : Tendsto (fun n => (t n:ℝ)/n) fine (𝓝 s)) :
    Tendsto (fun n => sample n (liftNode (t n) (v n))) fine (𝓝 (change x 0 s)) := by
  simp only [sample_lift]
  exact layer_limit a tt

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
