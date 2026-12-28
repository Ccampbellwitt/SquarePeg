import SquarePeg.PairedDepthsMesh

/-! # From continuous derivatives to parallel grid comparisons

The one-variable mean value theorem gives edge comparisons for
coordinate derivatives. Positive reparametrizations preserve the
comparisons used in the limiting grid argument.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

variable {U : Vec → ℝ} {D : Vec → Vec} {i : Axis} {d : ℤ}

def Up (D : Vec → Vec) (x : Vec) (i : Axis) (d : ℤ) :=
  (d = 1 ∧ 0 < D x i) ∨ (d = -1 ∧ D x i < 0)

theorem Up.unit {x : Vec} (h : Up D x i d) : d = 1 ∨ d = -1 :=
  h.imp And.left And.left

@[simp] theorem change_twice (a : Vec) (i : Axis) (s t : ℝ) :
    change (change a i s) i t = change a i t := by
  funext j
  by_cases e : j = i <;> simp [change,e]

@[simp] theorem change_apply (a : Vec) (i : Axis) (t : ℝ) :
    change a i t i = t := if_pos rfl

theorem slice_deriv
    (r : ∀ x i, HasDerivAt (fun t => U (change x i t)) (D x i) (x i)) (a : Vec) (i : Axis) (t : ℝ) :
    HasDerivAt (fun b => U (change a i b)) (D (change a i t) i) t := by
  simpa only [change_twice,change_apply] using r (change a i t) i

theorem edge_mvt
    (r : ∀ x i, HasDerivAt (fun t => U (change x i t)) (D x i) (x i)) (a : Vec) (i : Axis) (s : ℝ) :
    ∃ t ∈ Icc (0:ℝ) 1,
      U (change a i (a i + s)) - U a = D (change a i (a i + t*s)) i * s := by
  let F := fun t => U (change a i (a i + t*s))
  let G := fun t => D (change a i (a i + t*s)) i * s
  have h (t : ℝ) : HasDerivAt F (G t) t := by
    have g : HasDerivAt (fun z => a i + z*s) s t := by
      simpa using ((hasDerivAt_id' t).mul_const s).const_add (a i)
    exact (slice_deriv r a i _).comp t g
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)).continuousOn
    (fun t _ => h t)
  exact ⟨t,Ioo_subset_Icc_self ht,by simpa [F,G] using e.symm⟩


theorem edges_of_deriv
    (r : ∀ x i, HasDerivAt (fun t => U (change x i t)) (D x i) (x i)) :
    EdgeComparison U D := by
  intro a i s
  obtain ⟨t,ht,e⟩ := edge_mvt r a i s
  exact ⟨t,ht,1,zero_lt_one,by rw [mul_one,e]⟩

theorem increasing_edge (r : RegularBox U D) {a : ℕ → Vec} {x : Vec}
    (ta : Tendsto a fine (𝓝 x)) (u : Up D x i d) :
    ∀ᶠ n in fine, U (a n) < U (change (a n) i (a n i + (d:ℝ)/n)) := by
  choose z hz k hk he using fun n : ℕ => r.edges (a n) i ((d:ℝ)/n)
  obtain ⟨w,_,tw⟩ := fine_limit isCompact_Icc (Eventually.of_forall hz)
  have tc := (change_cont i).continuousAt.tendsto.comp
    (ta.prodMk_nhds ((ta.apply_nhds i).add (tw.mul (mesh_zero (d:ℝ)))))
  have t : Tendsto (fun n => change (a n) i (a n i + z n*((d:ℝ)/n))) fine (𝓝 x) := by
    simpa only [Function.comp_def,mul_zero,add_zero,change_same] using tc
  have td := (r.slopes.continuousAt.tendsto.comp t).apply_nhds i
  rcases u with ⟨rfl,l⟩|⟨rfl,l⟩
  · filter_upwards [fine_pos,td.eventually_const_lt l] with n hn h
    rw [← sub_pos,he]
    exact mul_pos (mul_pos h (by positivity)) (hk n)
  filter_upwards [fine_pos,td.eventually_lt_const l] with n hn h
  rw [← sub_pos,he]
  exact mul_pos (mul_pos_of_neg_of_neg h
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))) (hk n)


def Rising (F : Node → ℝ) (v : Node) (i : Axis) (d : ℤ) :=
  ∀ w, Near w v → F w < F (move w i d)

theorem rising_sample (r : RegularBox U D) {a : ℕ → Node} {x : Vec}
    (ta : Tendsto (fun n => sample n (a n)) fine (𝓝 x)) (u : Up D x i d) :
    ∀ᶠ n in fine, Rising (U ∘ sample n) (a n) i d := by
  unfold Rising
  apply fine_all
  intro b
  apply fine_imp
  intro nb
  have ts := near_limit (d := 1) (b := b) ta nb
  simpa only [Function.comp_def,sample_move] using increasing_edge r ts u

theorem near_move (v : Node) (i : Axis) (h : d = 1 ∨ d = -1) :
    Near (move v i (-d)) v := by
  intro j
  rcases h with rfl|rfl <;> by_cases e : j = i <;> simp [move,e]

theorem Rising.direct {F : Node → ℝ} {v : Node} (h : Rising F v i d) :
    F v < F (move v i d) := h v (fun j => by simp)

@[simp] theorem move_back (v : Node) (i : Axis) (d : ℤ) :
    move (move v i (-d)) i d = v := by simpa using move_move v i (-d)

theorem Rising.back {F : Node → ℝ} {v : Node} (h : Rising F v i d) (u : d = 1 ∨ d = -1) :
    F (move v i (-d)) < F v := by
  simpa only [move_back] using h _ (near_move v i u)

theorem Rising.backward {F : Node → ℝ} {v : Node} {X : Finset Node} {r : Node → ℕ}
    (h : Rising F v i d) (u : d = 1 ∨ d = -1) (hv : v ∈ X) (ord : Refines X F r) :
    Backward X r v i d := fun hw => ord _ hw _ hv (h.back u)

/-- A change of ordering cannot interfere with a shared strictly increasing direction. -/
theorem cancel_parallel {X : Finset Node} {v : Node} {r : Node → ℕ}
    (hv : v ∈ X) (u : d = 1 ∨ d = -1)
    (room : ∀ w ∈ X, w i = v i → move w i d ∈ X)
    (step : ∀ w ∈ X, Near w v → move w i d ∈ X → r w < r (move w i d)) :
    count X r v = 0 := by
  apply cancel_count u
  · intro w hw h j
    exact ⟨room w hw j,step w hw h (room w hw j)⟩
  intro h
  have e := step _ h (near_move v i u) (by simpa using hv)
  simpa using e

theorem room_box {n : ℕ} {v : Node} (h : move v i d ∈ box n)
    (w) (hw : w ∈ box n) (he : w i = v i) : move w i d ∈ box n := by
  have b := mem_box.mp h i
  rw [move_eq,← he] at b
  exact move_mem_box hw b.1 b.2

theorem Rising.cancel {F : Node → ℝ} {v : Node} {n : ℕ} {r : Node → ℕ}
    (h : Rising F v i d) (u : d = 1 ∨ d = -1) (hv : v ∈ box n)
    (room : move v i d ∈ box n) (ord : Refines (box n) F r) :
    count (box n) r v = 0 :=
  cancel_parallel hv u (room_box room) fun w hw he hm => ord w hw _ hm (h w he)

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
