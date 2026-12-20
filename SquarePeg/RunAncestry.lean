import SquarePeg.RunMeets

/-!
# Keeping local branches in the same full component

The receiving set need not be relatively closed. Take limits of
supported points on a fixed compact comparison. They survive every
local stage and lie in the closure of the receiving set.
-/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

variable {r : Plane → ℝ} {j : Plane → ℤ} {p q : Plane} {T K S : Set Plane}

namespace Window

def points (w : Window r j p q) : Set Plane := w.position '' w.test.weight.support

theorem points_compact (w : Window r j p q) : IsCompact w.points :=
  w.test.weight.support_closed.isCompact.image w.continuous_position

theorem inside {w : Window r j p q} (m : w.carries S) : S ⊆ w.points := by
  obtain ⟨x,hx,rfl⟩ := m
  exact image_mono (w.test.weight.saturated hx)

theorem inherits (w v : Window r j p q) (s : w.D ⊆ v.D) (h : v.receives K) :
    w.receives K := by
  obtain ⟨_,t,x,hx,rfl⟩ := h
  exact w.receives_mono (w.receive v s _ (w.compatible v s) hx) t

theorem ancestors (V : ℕ → Window r j p q) (grow : ∀ n, (V n).D ⊆ (V (n+1)).D)
    (c : IsCompact S) (l : IsPreconnected S) (m : p ∈ S) (n : q ∈ S)
    (t : S ⊆ (V 0).D) (i : ℕ) (h : (V i).receives K) :
    ∃ z ∈ K ∩ S, ∀ k ≤ i, z ∈ (V k).points := by
  induction i generalizing K with
  | zero =>
    obtain ⟨L,u,a⟩ := h
    obtain ⟨z,⟨v,w⟩,_⟩ := (V 0).meet ⟨L,Subset.rfl,a⟩ t c l m n
    refine ⟨z,⟨u v,w⟩,?_⟩
    intro k e
    exact Nat.eq_zero_of_le_zero e ▸ inside a v
  | succ i ih =>
    obtain ⟨L,u,a⟩ := h
    obtain ⟨z,⟨v,w⟩,f⟩ := ih ((V i).inherits _ (grow i) ⟨L,Subset.rfl,a⟩)
    refine ⟨z,⟨u v,w⟩,?_⟩
    intro k e
    rcases Nat.eq_or_lt_of_le e with rfl|lt
    · exact inside a v
    exact f k (Nat.le_of_lt_succ lt)

theorem through (V : ℕ → Window r j p q) (grow : ∀ n, (V n).D ⊆ (V (n+1)).D)
    (c : IsCompact S) (l : IsPreconnected S) (m : p ∈ S) (n : q ∈ S)
    (t : S ⊆ (V 0).D) (h : ∀ i, (V i).receives K) :
    ∃ z ∈ closure K ∩ S, ∀ i, z ∈ (V i).points := by
  let U := fun i : ℕ => (closure K ∩ S) ∩ ⋂ k ≤ i, (V k).points
  have a (i) : IsCompact (U i) :=
    (c.inter_left isClosed_closure).inter_right (isClosed_iInter fun k =>
      isClosed_iInter fun _ => (V k).points_compact.isClosed)
  have b (i) : (U i).Nonempty := by
    obtain ⟨z,⟨u,v⟩,f⟩ := ancestors V grow c l m n t i (h i)
    exact ⟨z,⟨subset_closure u,v⟩,mem_iInter₂.mpr f⟩
  have mono (i) : U (i+1) ⊆ U i := fun _ e =>
    ⟨e.1,mem_iInter₂.mpr fun k r => mem_iInter₂.mp e.2 k (Nat.le_succ_of_le r)⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    U mono b (a 0) (fun i => (a i).isClosed)
  exact ⟨z,(mem_iInter.mp hz 0).1,fun i =>
    mem_iInter₂.mp (mem_iInter.mp hz i).2 i le_rfl⟩

end Window
end SquarePeg.Run
