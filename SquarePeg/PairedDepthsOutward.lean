import SquarePeg.PairedDepthsRail

/-! # Reduction of all surviving counts to face counts -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

variable {U m : Vec → ℝ} {D : Vec → Vec} {n : ℕ} {b c : ℝ}

theorem fine_left (reg : RegularBox U D) :
    ∀ᶠ n in fine, ∀ v ∈ wall n 2 0, ∀ r, Refines (box n) (U ∘ sample n) r →
      count (box n) r v = count (wall n 2 0) r v := by
  apply fine_all
  intro v
  apply fine_imp
  intro hv
  have w := hv.mono fun _ a => mem_wall.mp a
  obtain ⟨x,hx,t⟩ := sample_limit (w.mono fun _ a => a.1)
  have l := (reg.left x hx (at_first t (w.mono fun _ a => a.2))).2
  have u : Up D x 2 (-1) := Or.inr ⟨rfl,l⟩
  filter_upwards [hv,rising_sample reg t u] with n h rise
  intro r ord
  obtain ⟨a,e⟩ := mem_wall.mp h
  apply count_wall h u.unit _ (rise.backward u.unit a ord)
  intro g
  have j := (mem_box.mp g 2).1
  simp [e] at j

theorem fine_right (reg : RegularBox U D) :
    ∀ᶠ n in fine, ∀ v ∈ wall n 2 n, ∀ r, Refines (box n) (U ∘ sample n) r →
      count (box n) r v = count (wall n 2 n) r v := by
  apply fine_all
  intro v
  apply fine_imp
  intro hv
  have w := hv.mono fun _ a => mem_wall.mp a
  obtain ⟨x,hx,t⟩ := sample_limit (w.mono fun _ a => a.1)
  have l := (reg.right x hx (at_last t (w.mono fun _ a => a.2))).2
  have u : Up D x 2 1 := Or.inl ⟨rfl,l⟩
  filter_upwards [hv,rising_sample reg t u] with n h rise
  intro r ord
  obtain ⟨a,e⟩ := mem_wall.mp h
  apply count_wall h u.unit _ (rise.backward u.unit a ord)
  intro g
  have j := (mem_box.mp g 2).2
  simp [e] at j

theorem fine_top (reg : RegularBox U D) (sel : Selected D m) :
    ∀ᶠ n in fine, ∀ v ∈ mask n 1 m, ∀ r, Refines (box n) (U ∘ sample n) r →
      count (box n) r v = count (face n) r v := by
  apply fine_all
  intro v
  apply fine_imp
  intro hv
  have w := hv.mono fun _ a => (mem_mask.mp a).1
  obtain ⟨x,hx,t⟩ := sample_limit (w.mono fun _ a => (mem_wall.mp a).1)
  have u : Up D x 0 1 := Or.inl ⟨rfl,(mask_limit sel hx t hv).2.2⟩
  filter_upwards [w,rising_sample reg t u] with n h rise
  intro r ord
  obtain ⟨a,e⟩ := mem_wall.mp h
  apply count_wall h u.unit _ (rise.backward u.unit a ord)
  intro g
  have j := (mem_box.mp g 0).2
  simp [e] at j

theorem away_ends (sel : Selected D m) (hn : 0 < n) {v : Node} (hv : v ∈ mask n 1 m) :
    v 2 ≠ 0 ∧ v 2 ≠ n := by
  obtain ⟨a,p⟩ := (top_mask hn).mp hv
  have g := (sel.inside _ (sample_mem hn (mem_wall.mp a).1) p.le).2.2.1
  exact ⟨fun e => g.1.ne (by simp [sample,e]),fun e => g.2.ne ((sample_one hn).mpr e)⟩

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
