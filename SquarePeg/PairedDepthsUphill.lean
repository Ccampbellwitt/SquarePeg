import SquarePeg.PairedDepthsDownhill
import SquarePeg.PairedDepthsMargins

/-! # Locating all grid vertices without a usable uphill direction -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

variable {U m : Vec → ℝ} {D : Vec → Vec} {n : ℕ} {b c : ℝ}

def Moving (U : Vec → ℝ) (n : ℕ) (v : Node) : Prop :=
  ∃ i d, (d = 1 ∨ d = -1) ∧ move v i d ∈ box n ∧ Rising (U ∘ sample n) v i d

theorem Moving.zero {v : Node} {r : Node → ℕ} (h : Moving U n v)
    (hv : v ∈ box n) (ord : Refines (box n) (U ∘ sample n) r) :
    count (box n) r v = 0 := by
  obtain ⟨_,_,u,room,up⟩ := h
  exact up.cancel u hv room ord

theorem Moving.uphill {v : Node} {r : Node → ℕ} (h : Moving U n v)
    (hv : v ∈ high U n c) (ord : Refines (box n) (U ∘ sample n) r) :
    ∃ w ∈ high U n c, Adjoins v w ∧ r v < r w := by
  obtain ⟨_,_,u,room,up⟩ := h
  obtain ⟨a,e⟩ := mem_high.mp hv
  exact ⟨_,mem_high.mpr ⟨room,e.trans up.direct⟩,move_adjoins v _ u,ord v a _ room up.direct⟩

variable {v : ℕ → Node} {x : Vec}


theorem stop_pos (reg : RegularBox U D)
    (hv : ∀ᶠ n in fine, v n ∈ box n) (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (stop : ∀ᶠ n in fine, ¬ Moving U n (v n)) {i : Axis} (p : 0 < D x i) :
    ∀ᶠ n in fine, v n i = n := by
  filter_upwards [hv,stop,rising_sample reg t (show Up D x i 1 from Or.inl ⟨rfl,p⟩)]
    with n h a u
  exact ((mem_box.mp h i).2).eq_or_lt.resolve_right
    (fun l => a ⟨i,1,Or.inl rfl,move_pos_box h l,u⟩)

theorem stop_neg (reg : RegularBox U D)
    (hv : ∀ᶠ n in fine, v n ∈ box n) (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (stop : ∀ᶠ n in fine, ¬ Moving U n (v n)) {i : Axis} (p : D x i < 0) :
    ∀ᶠ n in fine, v n i = 0 := by
  filter_upwards [hv,stop,rising_sample reg t (show Up D x i (-1) from Or.inr ⟨rfl,p⟩)]
    with n h a u
  exact (((mem_box.mp h i).1).eq_or_lt.resolve_right
    (fun l => a ⟨i,-1,Or.inr rfl,move_neg_box h l,u⟩)).symm

theorem stop_limit (reg : RegularBox U D)
    (hv : ∀ᶠ n in fine, v n ∈ box n) (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (stop : ∀ᶠ n in fine, ¬ Moving U n (v n)) : Blocked D x := by
  intro i
  exact ⟨fun l => le_of_not_gt fun a => l.ne (at_last t (stop_pos reg hv t stop a)),
    fun l => le_of_not_gt fun a => l.ne' (at_first t (stop_neg reg hv t stop a))⟩


def Summit (D : Vec → Vec) (x : Vec) := x 0 = 1 ∧ Tangent D x ∧ 0 < D x 0

theorem summit_limit (reg : RegularBox U D) (hc : 0 < c)
    (hx : x ∈ domain) (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (hv : ∀ᶠ n in fine, v n ∈ high U n c) (left : ∀ᶠ n in fine, v n 2 ≠ 0)
    (right : ∀ᶠ n in fine, v n 2 ≠ n)
    (stop : ∀ᶠ n in fine, ¬ Moving U n (v n)) : Summit D x := by
  have hb := hv.mono fun _ h => (mem_high.mp h).1
  have pos : 0 < U x := hc.trans_le (ge_of_tendsto (reg.cont.continuousAt.tendsto.comp t)
    (hv.mono fun _ h => (mem_high.mp h).2.le))
  apply reg.blocked x hx _ _ pos (stop_limit reg hb t stop)
  · apply (hx 2).1.lt_of_ne
    intro e
    obtain ⟨_,hn,he⟩ := (left.and (stop_neg reg hb t stop (reg.left _ hx e.symm).2)).exists
    exact hn he
  apply (hx 2).2.lt_of_ne
  intro e
  obtain ⟨_,hn,he⟩ := (right.and (stop_pos reg hb t stop (reg.right _ hx e).2)).exists
  exact hn he

theorem top_mask {w : Node} (hn : 0 < n) :
    w ∈ mask n 1 m ↔ w ∈ face n ∧ 0 < m (sample n w) := by
  rw [mem_mask]
  exact and_congr_right fun h => by rw [layer_top hn h]

theorem fine_summit (reg : RegularBox U D) (sel : Selected D m) (hc : 0 < c) :
    ∀ᶠ n in fine, ∀ w ∈ high U n c, w 2 ≠ 0 → w 2 ≠ n →
      ¬ Moving U n w → w ∈ mask n 1 m := by
  apply fine_all
  intro w
  apply fine_imp
  intro hw
  apply fine_imp
  intro hl
  apply fine_imp
  intro hr
  apply fine_imp
  intro stop
  have hb := hw.mono fun _ h => (mem_high.mp h).1
  obtain ⟨y,hy,t⟩ := sample_limit hb
  obtain ⟨top,tan,pos⟩ := summit_limit reg hc hy t hw hl hr stop
  have p := (sel.cont.continuousAt.tendsto.comp t).eventually_const_lt
    (sel.full _ hy top tan pos)
  filter_upwards [fine_pos,hb,stop_pos reg hb t stop pos,p] with n hn h e a
  exact (top_mask hn).mpr ⟨mem_wall.mpr ⟨h,e⟩,a⟩

theorem mask_limit (sel : Selected D m) (hx : x ∈ domain)
    (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (hv : ∀ᶠ n in fine, v n ∈ mask n 1 m) :
    x 0 = 1 ∧ 0 ≤ m x ∧ 0 < D x 0 := by
  have hh := (fine_pos.and hv).mono fun _ h => (top_mask h.1).mp h.2
  have nn := ge_of_tendsto (sel.cont.continuousAt.tendsto.comp t)
    (hh.mono fun _ h => h.2.le)
  exact ⟨at_last t (hh.mono fun _ h => (mem_wall.mp h.1).2), nn,
    (sel.inside _ hx nn).2.2.2⟩

theorem mask_summit (reg : RegularBox U D) (sel : Selected D m) (hx : x ∈ domain)
    (t : Tendsto (fun n => sample n (v n)) fine (𝓝 x))
    (hv : ∀ᶠ n in fine, v n ∈ mask n 1 m)
    (stop : ∀ᶠ n in fine, ¬ Moving U n (v n)) : Summit D x := by
  obtain ⟨top,nn,pos⟩ := mask_limit sel hx t hv
  have hb := hv.mono fun _ h => (mem_wall.mp (mem_mask.mp h).1).1
  have bl := stop_limit reg hb t stop
  obtain ⟨_,l,r,_⟩ := sel.inside _ hx nn
  exact ⟨top,⟨le_antisymm ((bl 1).1 l.2) ((bl 1).2 l.1),
    le_antisymm ((bl 2).1 r.2) ((bl 2).2 r.1)⟩,pos⟩

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
