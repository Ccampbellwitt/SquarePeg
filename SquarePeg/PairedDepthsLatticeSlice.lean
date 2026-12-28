import SquarePeg.PairedDepthsEdgeSlope
import SquarePeg.PairedDepthsReorder

/-! # Grid comparisons on variable slices of the scalar box -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

abbrev face (n : ℕ) := wall n 0 n

def layer (n : ℕ) (t : ℝ) (v : Node) : Vec := change (sample n v) 0 t

def mask (n : ℕ) (t : ℝ) (m : Vec → ℝ) : Finset Node :=
  (face n).filter (fun v => 0 < m (layer n t v))

variable {n : ℕ} {i : Axis} {d : ℤ} {v : Node}
  {U m : Vec → ℝ} {D : Vec → Vec}

theorem layer_top (hn : 0 < n) (hv : v ∈ face n) : layer n 1 v = sample n v := by
  unfold layer
  rw [← (sample_one hn).mpr (mem_wall.mp hv).2]
  exact change_same _ _

theorem mem_mask {t : ℝ} : v ∈ mask n t m ↔ v ∈ face n ∧ 0 < m (layer n t v) :=
  Finset.mem_filter

theorem layer_move (n : ℕ) (t : ℝ) (v : Node) {i : Axis} (hi : i ≠ 0) (d : ℤ) :
    layer n t (move v i d) = change (layer n t v) i (layer n t v i + d / (n:ℝ)) := by
  unfold layer
  rw [sample_move]
  funext j
  by_cases e : j = i
  · simp [change,e,hi]
  simp [change,e]

theorem layer_limit {a : ℕ → Node} {t : ℕ → ℝ} {x : Vec} {s : ℝ}
    (ta : Tendsto (fun n => sample n (a n)) fine (𝓝 x))
    (tt : Tendsto t fine (𝓝 s)) :
    Tendsto (fun n => layer n (t n) (a n)) fine (𝓝 (change x 0 s)) :=
  (change_cont 0).continuousAt.tendsto.comp (ta.prodMk_nhds tt)


theorem layer_rising (r : RegularBox U D) {a : ℕ → Node} {t : ℕ → ℝ} {x : Vec} {s : ℝ}
    (ta : Tendsto (fun n => sample n (a n)) fine (𝓝 x))
    (tt : Tendsto t fine (𝓝 s)) (i0 : i ≠ 0) (u : Up D (change x 0 s) i d) :
    ∀ᶠ n in fine, Rising (U ∘ layer n (t n)) (a n) i d := by
  unfold Rising
  apply fine_all
  intro b
  apply fine_imp
  intro nb
  have tb := layer_limit (near_limit (b := b) (d := 1) ta nb) tt
  simpa only [Function.comp_def,layer_move _ _ _ i0] using increasing_edge r tb u

theorem face_room (hi : i ≠ 0) (h : move v i d ∈ box n)
    (w : Node) (hw : w ∈ face n) (he : w i = v i) : move w i d ∈ face n := by
  obtain ⟨a,e⟩ := mem_wall.mp hw
  exact mem_wall.mpr ⟨room_box h w a he,(move_ne _ _ hi.symm).trans e⟩

def Parallel (n : ℕ) (F G : Node → ℝ) (v : Node) : Prop :=
  ∃ i d, i ≠ 0 ∧ (d = 1 ∨ d = -1) ∧ move v i d ∈ box n ∧
    Rising F v i d ∧ Rising G v i d

theorem Parallel.cancel {F G : Node → ℝ} {r : Node → ℕ}
    (h : Parallel n F G v) (hv : v ∈ face n)
    (ord : ∀ w ∈ face n, ∀ z ∈ face n, F w < F z → G w < G z → r w < r z) :
    count (face n) r v = 0 := by
  obtain ⟨i,d,i0,dz,room,f,g⟩ := h
  exact cancel_parallel hv dz (face_room i0 room)
    (fun w hw he hm => ord w hw _ hm (f _ he) (g _ he))


theorem move_pos_box (hv : v ∈ box n) (h : v i < n) : move v i 1 ∈ box n := by
  have l := (mem_box.mp hv i).1
  exact move_mem_box hv (by omega) (by omega)

theorem move_neg_box (hv : v ∈ box n) (h : 0 < v i) : move v i (-1) ∈ box n := by
  have l := (mem_box.mp hv i).2
  exact move_mem_box hv (by omega) (by omega)

theorem up_of_ne {x : Vec} (h : D x i ≠ 0) : ∃ d, Up D x i d := by
  rcases lt_or_gt_of_ne h with l|l
  · exact ⟨-1, Or.inr ⟨rfl,l⟩⟩
  exact ⟨1,Or.inl ⟨rfl,l⟩⟩

theorem tangent_step (sel : Selected D m) {x : Vec} (hx : x ∈ domain)
    (hm : 0 ≤ m x) (nt : ¬ Tangent D x) :
    ∃ i d, i ≠ 0 ∧ Up D x i d ∧ x i ∈ Ioo 0 1 := by
  obtain ⟨_,h1,h2,_⟩ := sel.inside x hx hm
  by_cases a : D x 1 = 0
  · obtain ⟨d,hd⟩ := up_of_ne (D := D) (i := 2) (x := x) (fun b => nt ⟨a,b⟩)
    exact ⟨2,d,by decide,hd,h2⟩
  obtain ⟨d,hd⟩ := up_of_ne a
  exact ⟨1,d,by decide,hd,h1⟩

theorem fine_room {a : ℕ → Node} {x : Vec}
    (ha : ∀ᶠ n in fine, a n ∈ box n)
    (ta : Tendsto (fun n => sample n (a n)) fine (𝓝 x))
    (hi : x i ∈ Ioo 0 1) (dz : d = 1 ∨ d = -1) :
    ∀ᶠ n in fine, move (a n) i d ∈ box n := by
  rcases dz with rfl|rfl
  · exact (ha.and (room_pos ta hi.2)).mono fun _ h => move_pos_box h.1 h.2
  exact (ha.and (room_neg ta hi.1)).mono fun _ h => move_neg_box h.1 h.2

theorem layer_parallel (reg : RegularBox U D) (sel : Selected D m)
    {a : ℕ → Node} {t u : ℕ → ℝ} {x : Vec} {s : ℝ}
    (ha : ∀ᶠ n in fine, a n ∈ box n)
    (ta : Tendsto (fun n => sample n (a n)) fine (𝓝 x))
    (tt : Tendsto t fine (𝓝 s)) (tu : Tendsto u fine (𝓝 s))
    (hx : change x 0 s ∈ domain) (zero : m (change x 0 s) = 0) :
    ∀ᶠ n in fine, Parallel n (U ∘ layer n (t n)) (U ∘ layer n (u n)) (a n) := by
  obtain ⟨i,d,i0,up,mid⟩ := tangent_step sel hx zero.ge (fun h => sel.strict _ hx h zero)
  simp only [change,if_neg i0] at mid
  filter_upwards [fine_room ha ta mid up.unit,layer_rising reg ta tt i0 up,
    layer_rising reg ta tu i0 up] with n room h k
  exact ⟨i,d,i0,up.unit,room,h,k⟩

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
