import SquarePeg.PairedDepthsLatticeSlice

/-! # Changing the selected vertices and the order in a slice -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set Finset

variable {U m : Vec → ℝ} {D : Vec → Vec} {n : ℕ} {s t : ℝ}

/-- If a star straddles the mask, both slices have a common increasing
direction. The radius two allows the intermediate vertex in a rank swap. -/
def Collar (U : Vec → ℝ) (n : ℕ) (s t : ℝ) (A B : Finset Node) : Prop :=
  ∀ v a b : Node, v ∈ face n → b ∈ face n →
    (∀ i, |a i - v i| ≤ 2) → (∀ i, |b i - v i| ≤ 2) →
    (a ∈ A ∨ a ∈ B) → (b ∉ A ∨ b ∉ B) →
    Parallel n (U ∘ layer n s) (U ∘ layer n t) v

theorem fine_collar (reg : RegularBox U D) (sel : Selected D m) :
    ∀ᶠ n : ℕ in fine, ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → |t - s| ≤ 1 / n →
      Collar U n s t (mask n s m) (mask n t m) := by
  unfold Collar
  apply fine_all
  intro s
  apply fine_all
  intro t
  apply fine_imp
  intro hs
  apply fine_imp
  intro close
  obtain ⟨y,hy,ts⟩ := fine_limit isCompact_Icc hs
  have tt := thin_limit ts close
  apply fine_all
  intro v
  apply fine_all
  intro a
  apply fine_all
  intro b
  apply fine_imp
  intro hv
  have vb := hv.mono fun _ h => (mem_wall.mp h).1
  obtain ⟨x,hx,tv⟩ := sample_limit vb
  apply fine_imp
  intro hb
  apply fine_imp
  intro na
  apply fine_imp
  intro nb
  apply fine_imp
  intro pos
  apply fine_imp
  intro neg
  have ta := near_limit (a := v) (b := a) (d := 2) tv na
  have tb := near_limit (a := v) (b := b) (d := 2) tv nb
  apply layer_parallel reg sel vb tv ts tt (change_mem hx 0 hy)
  apply le_antisymm
  · rcases Ultrafilter.eventually_or.mp neg with h|h
    · apply le_of_tendsto (sel.cont.continuousAt.tendsto.comp (layer_limit tb ts))
      exact (hb.and h).mono fun _ z => le_of_not_gt fun l => z.2 (mem_mask.mpr ⟨z.1,l⟩)
    apply le_of_tendsto (sel.cont.continuousAt.tendsto.comp (layer_limit tb tt))
    exact (hb.and h).mono fun _ z => le_of_not_gt fun l => z.2 (mem_mask.mpr ⟨z.1,l⟩)
  rcases Ultrafilter.eventually_or.mp pos with h|h
  · apply ge_of_tendsto (sel.cont.continuousAt.tendsto.comp (layer_limit ta ts))
    exact h.mono fun _ z => (mem_mask.mp z).2.le
  apply ge_of_tendsto (sel.cont.continuousAt.tendsto.comp (layer_limit ta tt))
  exact h.mono fun _ z => (mem_mask.mp z).2.le


theorem sum_on {X Y : Finset Node} (sub : X ⊆ Y) (f : Node → ℤ) :
    (∑ v ∈ X, f v) = ∑ v ∈ Y, if v ∈ X then f v else 0 := by
  rw [sum_ite_mem,Finset.inter_eq_right.mpr sub]

theorem Collar.transport {A B : Finset Node} (h : Collar U n s t A B)
    (a0 : A ⊆ face n) (b0 : B ⊆ face n) {r p : Node → ℕ}
    (ir : Set.InjOn r ↑(face n)) (ip : Set.InjOn p ↑(face n))
    (fr : Refines (face n) (U ∘ layer n s) r) (fp : Refines (face n) (U ∘ layer n t) p) :
    (∑ v ∈ A, count (face n) r v) = ∑ v ∈ B, count (face n) p v := by
  trans ∑ v ∈ A, count (face n) p v
  · apply transport_count _ _ a0 r p ir ip
    intro q _ ord v hv st
    obtain ⟨a,_,b,hb,na,nb,ha,nh⟩ := st
    have u := h v a b hv hb na nb (Or.inl ha) (Or.inl nh)
    exact u.cancel hv (fun w hw z hz l l' => ord w hw z hz (fr w hw z hz l) (fp w hw z hz l'))
  rw [sum_on a0,sum_on b0]
  apply sum_congr rfl
  intro v hv
  have near : ∀ i, |v i - v i| ≤ 2 := fun i => by simp
  have zero (a : v ∈ A ∨ v ∈ B)
      (b : v ∉ A ∨ v ∉ B) : count (face n) p v = 0 :=
    (h v v v hv hv near near a b).cancel hv (fun w hw z hz _ l => fp w hw z hz l)
  split_ifs with a b b
  · rfl
  · exact zero (Or.inl a) (Or.inr b)
  · exact (zero (Or.inr b) (Or.inl a)).symm
  rfl

theorem mask_empty (sel : Selected D m) (hn : 0 < n) : mask n 0 m = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v h
  obtain ⟨hv,hm⟩ := mem_mask.mp h
  have hx := change_mem (sample_mem hn (mem_wall.mp hv).1) 0 (Set.left_mem_Icc.mpr zero_le_one)
  have l := (sel.inside _ hx hm.le).1
  simp at l


/-- Transport through consecutive horizontal planes for an arbitrary
sequence of masks whose collars have parallel increases. -/
theorem discrete_transport (hn : 0 < n) (A : ℕ → Finset Node)
    (sub : ∀ k, A k ⊆ face n) (zero : A 0 = ∅)
    (collar : ∀ k : ℕ, k < n →
      Collar U n (k/n : ℝ) (((k+1:ℕ):ℝ)/n) (A k) (A (k+1))) :
    ∀ r, Set.InjOn r ↑(box n) → Refines (box n) (U ∘ sample n) r →
      (∑ v ∈ A n, count (face n) r v) = 0 := by
  have nz : (0:ℝ) < n := by exact_mod_cast hn
  have step (k : ℕ) (hk : k ≤ n) (p : Node → ℕ) (ip : Set.InjOn p ↑(face n))
      (fp : Refines (face n) (U ∘ layer n (k/n : ℝ)) p) :
      (∑ v ∈ A k, count (face n) p v) = 0 := by
    induction k generalizing p with
    | zero => simp [zero]
    | succ k ih =>
      have h : k ≤ n := by omega
      obtain ⟨r,ir,fr⟩ := exists_rank (face n) (U ∘ layer n (k/n : ℝ))
      exact ((collar k hk).transport (sub k) (sub _) ir ip fr fp).symm.trans (ih h r ir fr)
  intro r ir fr
  have top := step n le_rfl r (ir.mono (show ↑(face n) ⊆ (box n : Set Node) from
    fun _ hv => (mem_wall.mp hv).1))
  rw [div_self nz.ne'] at top
  apply top
  intro v hv w hw h
  simp only [Function.comp_apply,layer_top hn hv,layer_top hn hw] at h
  exact fr _ (mem_wall.mp hv).1 _ (mem_wall.mp hw).1 h

/-- The selected sum is zero on the top face for any full-grid ranking. -/
theorem fine_transport (reg : RegularBox U D) (sel : Selected D m) :
    ∀ᶠ n in fine, ∀ r, Set.InjOn r ↑(box n) → Refines (box n) (U ∘ sample n) r →
      (∑ v ∈ mask n 1 m, count (face n) r v) = 0 := by
  filter_upwards [fine_pos, fine_collar reg sel] with n hn collar
  have nz : (0:ℝ) < n := by exact_mod_cast hn
  let A := fun k : ℕ => mask n (k/n : ℝ) m
  have step (k : ℕ) (hk : k < n) :
      Collar U n (k/n : ℝ) (((k+1:ℕ):ℝ)/n) (A k) (A (k+1)) := by
    have h : k ≤ n := hk.le
    have mem : (k/n : ℝ) ∈ Set.Icc 0 1 :=
      ⟨by positivity,(div_le_one nz).mpr (by exact_mod_cast h)⟩
    have near : |((k+1:ℕ):ℝ)/n - k/n| ≤ 1/n := by
      rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_pos (by positivity)]
    exact collar _ _ mem near
  have top := discrete_transport hn A (fun _ => filter_subset _ _)
    (by simp [A,mask_empty sel hn]) step
  simpa only [A,div_self nz.ne'] using top

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
