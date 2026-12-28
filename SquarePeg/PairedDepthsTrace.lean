import SquarePeg.PairedDepthsReach

/-! # A sign test on the selected tangencies of a high component

The auxiliary test can separate a proposed top component from an exact
action level. If such a separation existed, the sign mask could be
transported inside the grid component joining the two ends.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

structure SeparatesLevel (U : Vec → ℝ) (D : Vec → Vec) (m f : Vec → ℝ) (c : ℝ) : Prop where
  cont : Continuous f
  top : ∀ x ∈ domain, x 0 = 1 → 0 < f x
  clear : ∀ x ∈ domain, Tangent D x → 0 ≤ m x → 0 ≤ f x → c ≤ U x →
    0 < f x ∧ c < U x

variable {U m f : Vec → ℝ} {D : Vec → Vec} {c : ℝ} {q : ℕ → Node}

theorem SeparatesLevel.patch_top (sep : SeparatesLevel U D m f c)
    {n : ℕ} (hn : 0 < n) (X : Finset Node) :
    patch n (fun x => min (m x) (f x)) X n = mask n 1 m ∩ X := by
  rw [Lattice.patch_top hn]
  congr 1
  ext v
  rw [top_mask hn,top_mask hn]
  refine and_congr_right fun hv => ?_
  have hx := sample_mem hn (mem_wall.mp hv).1
  have p := sep.top _ hx ((sample_one hn).mpr (mem_wall.mp hv).2)
  simp [lt_min_iff,p]

theorem SeparatesLevel.patch_bottom (sel : Selected D m)
    {n : ℕ} (hn : 0 < n) (X : Finset Node) :
    patch n (fun x => min (m x) (f x)) X 0 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v h
  obtain ⟨a,p,k⟩ := mem_patch.mp h
  have e : v ∈ patch n m X 0 := mem_patch.mpr ⟨a,(lt_min_iff.mp p).1,k⟩
  rw [Lattice.patch_bottom sel X hn] at e
  exact Finset.notMem_empty _ e

def traceSet (U m f : Vec → ℝ) (c : ℝ) (q : ℕ → Node) (n k : ℕ) :=
  patch n (fun x => min (m x) (f x)) (basin (high U n c) (q n)) k


theorem trace_limit (reg : RegularBox U D) (sel : Selected D m)
    (sep : SeparatesLevel U D m f c) {a : ℕ → Node} {j : ℕ → ℕ} {x : Vec}
    (t : Tendsto (fun n => sample n (liftNode (j n) (a n))) fine (𝓝 x))
    (ha : ∀ᶠ n in fine, a n ∈ traceSet U m f c q n (j n)) :
    0 ≤ m x ∧ 0 ≤ f x ∧ c ≤ U x := by
  have g := ha.mono fun _ h => mem_patch.mp h
  refine ⟨ge_of_tendsto (sel.cont.continuousAt.tendsto.comp t)
    (g.mono fun _ h => (lt_min_iff.mp h.2.1).1.le),
    ge_of_tendsto (sep.cont.continuousAt.tendsto.comp t)
      (g.mono fun _ h => (lt_min_iff.mp h.2.1).2.le),?_⟩
  apply ge_of_tendsto (reg.cont.continuousAt.tendsto.comp t)
  exact g.mono fun _ h => (mem_high.mp (basin_sub _ _ h.2.2)).2.le

theorem trace_crossing (reg : RegularBox U D) (sel : Selected D m)
    (sep : SeparatesLevel U D m f c) {a b : ℕ → Node} {j k : ℕ → ℕ} {x : Vec}
    (hx : x ∈ domain)
    (ta : Tendsto (fun n => sample n (liftNode (j n) (a n))) fine (𝓝 x))
    (tb : Tendsto (fun n => sample n (liftNode (k n) (b n))) fine (𝓝 x))
    (ha : ∀ᶠ n in fine, a n ∈ traceSet U m f c q n (j n))
    (hb : ∀ᶠ n in fine, b n ∉ traceSet U m f c q n (k n))
    (bf : ∀ᶠ n in fine, b n ∈ face n) (hk : ∀ᶠ n in fine, k n ≤ n) :
    0 ≤ m x ∧ ¬ Tangent D x := by
  obtain ⟨nn,nf,l⟩ := trace_limit reg sel sep ta ha
  refine ⟨nn,?_⟩
  intro tg
  obtain ⟨pf,p⟩ := sep.clear _ hx tg nn nf l
  have pm := nn.lt_of_ne (sel.strict _ hx tg).symm
  have hl := ha.mono fun _ h => (mem_patch.mp h).2.2
  have hr := (bf.and hk).mono fun _ z => lift_in_box (mem_wall.mp z.1).1 z.2
  have reach := fine_basin reg.cont hl hr ta tb p
  have m' := (sel.cont.continuousAt.tendsto.comp tb).eventually_const_lt pm
  have f' := (sep.cont.continuousAt.tendsto.comp tb).eventually_const_lt pf
  obtain ⟨_,h,a',b',c',k'⟩ := (hb.and (bf.and (m'.and (f'.and reach)))).exists
  exact h (mem_patch.mpr ⟨a',lt_min b' c',k'⟩)

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
