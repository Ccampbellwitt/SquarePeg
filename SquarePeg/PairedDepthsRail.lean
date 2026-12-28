import SquarePeg.PairedDepthsUphill

/-! # A discrete connection across the top face

We approximate the common rail by one row. At a limiting top tangency
the entire segment to that row has a strict margin. This controls every
vertex of the discrete segment even when the starting vertex moves.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

variable {U m : Vec → ℝ} {D : Vec → Vec} {n : ℕ} {b c : ℝ}

def row (b : ℝ) (n : ℕ) : ℤ := ⌊b * n⌋

theorem row_mem (hb : 0 ≤ b) (h : b ≤ 1) (n : ℕ) :
    0 ≤ row b n ∧ row b n ≤ n := by
  refine ⟨Int.floor_nonneg.mpr (by positivity),?_⟩
  have k := (Int.floor_le (b * n)).trans (mul_le_of_le_one_left (Nat.cast_nonneg n) h)
  unfold row
  exact_mod_cast k

theorem row_limit (b : ℝ) :
    Tendsto (fun n : ℕ => (row b n : ℝ)/n) fine (𝓝 b) := by
  apply thin_limit (c := 1) (a := fun _ => b) tendsto_const_nhds
  filter_upwards [fine_pos] with n hn
  have nz : (0:ℝ) < n := by positivity
  have lo := Int.floor_le (b*n)
  have hi := Int.lt_floor_add_one (b*n)
  rw [show (row b n:ℝ) / n - b = ((row b n:ℝ) - b*n) / n by field_simp; ring,abs_div,abs_of_pos nz]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by unfold row; constructor <;> linarith)) nz.le

theorem fine_ends (h : ∀ x ∈ domain, x 2 = 0 ∨ x 2 = 1 → c < U x) (hn : 0 < n) :
    ∀ w ∈ box n, w 2 = 0 ∨ w 2 = n → w ∈ high U n c := by
  intro w hw e
  refine mem_high.mpr ⟨hw,h _ (sample_mem hn hw) ?_⟩
  exact e.imp (fun k => by simp [sample,k]) (sample_one hn).mpr

theorem fine_rail (reg : RegularBox U D)
    (h : ∀ x ∈ domain, x 0 = 1 → x 1 = b → c < U x) :
    ∀ᶠ n in fine, ∀ w ∈ box n, w 0 = n → w 1 = row b n → w ∈ high U n c := by
  apply fine_all
  intro w
  apply fine_imp
  intro hw
  apply fine_imp
  intro top
  apply fine_imp
  intro eq
  obtain ⟨x,hx,t⟩ := sample_limit hw
  have e : x 1 = b := tendsto_nhds_unique (t.apply_nhds 1) ((row_limit b).congr'
    (eq.mono fun n k => by simp [sample,k]))
  have l := (reg.cont.continuousAt.tendsto.comp t).eventually_const_lt
    (h _ hx (at_last t top) e)
  exact (hw.and l).mono fun _ a => mem_high.mpr a


def ToRail (U : Vec → ℝ) (b c : ℝ) (n : ℕ) (v : Node) : Prop :=
  v 0 = n ∧ row b n ≤ v 1 ∧ ∀ w ∈ box n, w 0 = n → w 2 = v 2 →
    row b n ≤ w 1 → w 1 ≤ v 1 → w ∈ high U n c

theorem summit_segment (reg : RegularBox U D) (h : Margins U D b c)
    {v : ℕ → Node} {x : Vec} (hx : x ∈ domain)
    (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (top : ∀ᶠ n in fine, v n 0 = n) (s : Summit D x) :
    ∀ᶠ n in fine, ToRail U b c n (v n) := by
  obtain ⟨l,seg⟩ := h.segment _ hx s.1 s.2.1 s.2.2
  have small : ∀ᶠ n in fine, row b n ≤ v n 1 := by
    filter_upwards [(row_limit b).eventually_lt (t.apply_nhds 1) l,fine_pos] with n lt hn
    have a := (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < n)).mp lt
    exact (Int.cast_lt.mp a).le
  refine top.and (small.and ?_)
  apply fine_all
  intro w
  apply fine_imp
  intro hw
  apply fine_imp
  intro wt
  apply fine_imp
  intro z
  apply fine_imp
  intro lo
  apply fine_imp
  intro hi
  obtain ⟨y,_,tw⟩ := sample_limit hw
  have eq : change x 1 (y 1) = y := by
    have e : x 2 = y 2 := tendsto_nhds_unique (t.apply_nhds 2)
      ((tw.apply_nhds 2).congr' (z.mono fun _ a => by simp [sample,a]))
    funext j
    fin_cases j <;> simp [change,s.1,at_last tw wt,e]
  have l1 : b ≤ y 1 := le_of_tendsto_of_tendsto (row_limit b) (tw.apply_nhds 1)
    (lo.mono fun n a => div_le_div_of_nonneg_right (Int.cast_le.mpr a) (Nat.cast_nonneg n))
  have l2 : y 1 ≤ x 1 := le_of_tendsto_of_tendsto (tw.apply_nhds 1) (t.apply_nhds 1)
    (hi.mono fun n a => div_le_div_of_nonneg_right (Int.cast_le.mpr a) (Nat.cast_nonneg n))
  have g := seg (y 1) ⟨l1,l2⟩
  rw [eq] at g
  have p := (reg.cont.continuousAt.tendsto.comp tw).eventually_const_lt g
  exact (hw.and p).mono fun _ a => mem_high.mpr a


theorem ToRail.mem {w : Node} (t : ToRail U b c n w) (hw : w ∈ box n) :
    w ∈ high U n c := t.2.2 w hw t.1 rfl t.2.1 le_rfl

theorem fine_segment (reg : RegularBox U D) (sel : Selected D m) (h : Margins U D b c) :
    ∀ᶠ n in fine, ∀ v ∈ mask n 1 m, ¬ Moving U n v → ToRail U b c n v := by
  apply fine_all
  intro v
  apply fine_imp
  intro hv
  apply fine_imp
  intro stop
  have w := hv.mono fun _ a => mem_wall.mp (mem_mask.mp a).1
  obtain ⟨x,hx,t⟩ := sample_limit (w.mono fun _ a => a.1)
  exact summit_segment reg h hx t (w.mono fun _ a => a.2) (mask_summit reg sel hx t hv stop)

theorem fine_high (reg : RegularBox U D) (sel : Selected D m) (h : Margins U D b c) :
    ∀ᶠ n in fine, Linked (high U n c : Set Node) := by
  filter_upwards [fine_pos,fine_rail reg h.rail,fine_summit reg sel h.pos,fine_segment reg sel h]
    with n hn rail summit seg
  obtain ⟨r,_,ord⟩ := exists_rank (box n) (U ∘ sample n)
  have row_ok := row_mem h.railPos.le h.railLt.le n
  apply linked_high (high_sub _ _ _) r _ row_ok.1 row_ok.2 (fine_ends h.ends hn) rail
  intro v hv l j
  by_cases mv : Moving U n v
  · exact Or.inl (mv.uphill hv ord)
  exact Or.inr (seg v (summit v hv l j mv) mv)

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
