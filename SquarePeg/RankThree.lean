import SquarePeg.AnchorBands

/-! At the middle rank of three anchors, any two anchors disjoint
from the endpoints belong to opposite open arcs. -/
noncomputable section
namespace SquarePeg.Quadrant
open scoped Classical

theorem rank_three {p : Pair} {a b c : Circle} (hp : p ∈ distinct) (bc : b ≠ c)
    (hb : p.1 ≠ b ∧ p.2 ≠ b) (hc : p.1 ≠ c ∧ p.2 ≠ c)
    (rank : AtRank {a,b,c} 2 p) : score b p * score c p < 0 := by
  have nb : score b p ≠ 0 := fun e => ((score_zero hp).mp e).elim hb.1 hb.2
  have nc : score c p ≠ 0 := fun e => ((score_zero hp).mp e).elim hc.1 hc.2
  rcases lt_or_gt_of_ne nb with lb|gb <;> rcases lt_or_gt_of_ne nc with lc|gc
  · have sub : ({a,b,c} : Finset Circle).filter (fun x => 0 ≤ score x p) ⊆ {a} := by
      intro x hx
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl
      · exact Finset.mem_singleton_self _
      · exact (not_le_of_gt lb h).elim
      · exact (not_le_of_gt lc h).elim
    have bad := rank.2.trans (Finset.card_le_card sub)
    simp at bad
  · exact mul_neg_of_neg_of_pos lb gc
  · exact mul_neg_of_pos_of_neg gb lc
  · have sub : ({b,c} : Finset Circle) ⊆
        ({a,b,c} : Finset Circle).filter (fun x => 0 < score x p) := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨by simp,gb⟩
      · exact Finset.mem_filter.mpr ⟨by simp,gc⟩
    have bad := (Finset.card_le_card sub).trans_lt rank.1
    simp [bc] at bad

end SquarePeg.Quadrant
