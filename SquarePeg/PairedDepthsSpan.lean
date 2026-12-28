import SquarePeg.PairedDepthsTraceCollar

/-! # The high component joining the end faces -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

structure Passage (U : Vec → ℝ) (b c : ℝ) : Prop where
  low : 0 < b
  high : b < 1
  ends : ∀ x ∈ domain, x 2 = 0 ∨ x 2 = 1 → c < U x
  rail : ∀ x ∈ domain, x 0 = 1 → x 1 = b → c < U x

variable {U m f : Vec → ℝ} {D : Vec → Vec} {n : ℕ} {b c : ℝ}

def start (b : ℝ) (n : ℕ) : Node :=
  fun i => if i = 0 then n else if i = 1 then row b n else 0

def crossing (U : Vec → ℝ) (b c : ℝ) (n : ℕ) :=
  basin (high U n c) (start b n)

theorem rectangleOf.fixed {v w z : Node} (h : rectangleOf v w z)
    {i : Axis} (e : v i = w i) : z i = v i := by
  have k := h i
  omega

theorem joins_ends (h : Passage U b c) (hn : 0 < n)
    (rail : ∀ w ∈ box n, w 0 = n → w 1 = row b n → w ∈ high U n c)
    (v : Node) (hv : v ∈ box n) (endv : v 2 = 0 ∨ v 2 = n) :
    v ∈ crossing U b c n := by
  have hr := row_mem h.low.le h.high.le n
  have start_in : start b n ∈ box n := by
    apply mem_box.mpr
    intro j
    unfold start
    split_ifs <;> omega
  let w : Node := fun i => if i = 2 then v i else start b n i
  have w_in : w ∈ box n := by
    apply mem_box.mpr
    intro j
    by_cases e : j = 2
    · simpa only [w,if_pos e] using mem_box.mp hv j
    simpa only [w,if_neg e] using mem_box.mp start_in j
  have mid : Connects (high U n c) (start b n) w := by
    apply connects_rect
    intro z hz
    have r : rectangleOf (start b n) w z := hz
    exact rail z (rectangle_mem start_in w_in r)
      ((r.fixed (i := 0) (by simp [w])).trans (by simp [start]))
      ((r.fixed (i := 1) (by simp [w])).trans (by simp [start]))
  apply mem_basin.mpr
  apply mid.trans
  apply connects_rect
  intro z hz
  have r : rectangleOf w v z := hz
  have wz : w 2 = v 2 := by simp [w]
  have zv := (r.fixed wz).trans wz
  exact fine_ends h.ends hn z (rectangle_mem w_in hv r) (by rw [zv]; exact endv)

theorem fine_joins (reg : RegularBox U D) (h : Passage U b c) :
    ∀ᶠ n in fine, ∀ v ∈ box n, v 2 = 0 ∨ v 2 = n → v ∈ crossing U b c n :=
  (fine_pos.and (fine_rail reg h.rail)).mono fun _ a => joins_ends h a.1 a.2


/-- A negative contribution on the top in the high component joining
the ends. Other components at the same threshold are not counted. -/
theorem fine_negative (reg : RegularBox U D) (sel : Selected D m)
    (h : Passage U b c) (p : 0 < c) :
    ∀ᶠ n in fine, ∀ r, Set.InjOn r ↑(box n) → Refines (box n) (U ∘ sample n) r →
      (∑ v ∈ mask n 1 m ∩ crossing U b c n, count (face n) r v) ≤ -1 := by
  filter_upwards [fine_pos,fine_joins reg h,fine_low reg p,fine_left reg,fine_right reg,
    fine_top reg sel,fine_summit reg sel p] with n hn ends low left right top summit
  intro r inj ord
  let X := crossing U b c n
  let A := mask n 1 m ∩ X
  have xh : X ⊆ high U n c := basin_sub _ _
  have sub : X ⊆ box n := Finset.Subset.trans xh (high_sub _ _ _)
  have ma : A ⊆ box n := fun _ a => sub (Finset.mem_inter.mp a).2
  have away (v) (hv : v ∈ A) := away_ends sel hn (Finset.mem_inter.mp hv).1
  have inside (v) (hv : v ∈ X) (e : v 2 ≠ 0) (j : v 2 ≠ n)
      (ne : count (box n) r v ≠ 0) : v ∈ A :=
    Finset.mem_inter.mpr ⟨summit v (xh hv) e j (fun z => ne (z.zero (sub hv) ord)),hv⟩
  have sum := boundary_sum (count (box n) r) hn sub ma ends away inside
    (fun _ hv _ => (Finset.mem_inter.mp hv).2)
  have l := end_total (i := 2) (k := 0) inj le_rfl (by omega)
    (fun v hv => left v hv r ord)
  have a := end_total (i := 2) (k := n) inj (by omega) le_rfl
    (fun v hv => right v hv r ord)
  have e : (∑ v ∈ X, count (box n) r v) = euler X := euler_basin _ _ ord inj
  have t : (∑ v ∈ A, count (box n) r v) = ∑ v ∈ A, count (face n) r v :=
    Finset.sum_congr rfl (fun v hv => top v (Finset.mem_inter.mp hv).1 r ord)
  rw [l,a,t,e] at sum
  have bound : euler X ≤ 1 :=
    euler_bound X (linked_basin _ _) (linked_basin_compl low _)
  change (∑ v ∈ A, count (face n) r v) ≤ -1
  omega

theorem no_separation_pos (reg : RegularBox U D) (sel : Selected D m)
    (h : Passage U b c) (p : 0 < c) (sep : SeparatesLevel U D m f c) : False := by
  obtain ⟨n,neg,z⟩ := ((fine_negative reg sel h p).and
    (fine_trace_sum reg sel sep (start b))).exists
  obtain ⟨r,inj,ord⟩ := exists_rank (box n) (U ∘ sample n)
  have k := neg r inj ord
  unfold crossing at k
  rw [z r inj ord] at k
  norm_num at k

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
