import SquarePeg.RunClass

/-!
# The complementary local count detects later G

Subtract precisely the clopen class with the same vanishing index
and positive order in the full strip. Its global count vanishes on
the avoiding comparison. On the short strip the remaining local
count sees the other end of that class.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Test

variable {γ : ℝ → ℂ} {a : Sectors γ} {z : Plane} {b : ℝ}
  (h : Calibrated a)
include h

theorem position (m : z ∈ band 1) (e : r a z = 0) :
    pred γ z = γ (z.2 + Test.G.span a z) ∧ z.2 + Test.G.span a z < z.1 + 1 := by
  have F := (target h m).zx.symm
  have E := (a.boundary _).mp (show a.ρ (pred γ z) = 0 from e)
  have w := h.seek E F
  have u := a.positive _ (mem_range_self _) _ E F
  have v : z.2 + Test.G.span a z = z.1 + gap a.k (γ z.1) (pred γ z) := by
    change z.2 + -1 * (gap a.k (γ z.1) (γ z.2) - gap a.k (γ z.1) (pred γ z)) = _
    rw [h.forward m.1 m.2]
    ring
  rw [v]
  exact ⟨w.symm,add_lt_add_left u.2 _⟩

namespace Short
variable (s : Short a b)
include s

omit h in
theorem strip : band b ⊆ band 1 := band_mono (s.small.trans (by norm_num))

theorem key (m : z ∈ band b) (e : r a z = 0) :
    Test.G.level a z - Test.G.inside a z = Test.G.span a z :=
  a.diff (target h (s.strip m)) e

theorem unit_charge (m : z ∈ band b) (e : r a z = 0) (j : charge a z ≠ 0) :
    charge a z = 1 ∧ group a z = 1 := by
  obtain ⟨i,w⟩ := s.selected h m e j
  have t : near (Test.G.level a z) = near (Test.G.inside a z) ∨
      near (Test.G.level a z) = near (Test.G.inside a z) + 1 :=
    (s.data h).jump ⟨z,m⟩ e
  refine ⟨?_, if_pos ⟨i,by linarith⟩⟩
  unfold charge minus plus threshold at j ⊢
  split_ifs at * <;> omega

theorem late (m : z ∈ band b) (e : r a z = 0) (j : complement a z ≠ 0) :
    Test.G.inside a z = 0 ∧ 0 < Test.G.span a z ∧ Test.G.span a z < 1/4 := by
  change charge a z - group a z ≠ 0 at j
  have u : charge a z = 0 := by
    by_contra ne
    exact j (sub_eq_zero.mpr ((s.unit_charge h m e ne).1.trans (s.unit_charge h m e ne).2.symm))
  have l : Test.G.inside a z = 0 ∧ 0 < Test.G.span a z := by
    by_contra a'
    exact j (by rw [u,group,if_neg a',sub_zero])
  have q := s.key h m e
  rw [l.1,sub_zero] at q
  refine ⟨l.1,l.2,?_⟩
  have t : near (Test.G.level a z) = near (Test.G.inside a z) ∨
      near (Test.G.level a z) = near (Test.G.inside a z) + 1 :=
    (s.data h).jump ⟨z,m⟩ e
  have n : near (Test.G.inside a z) = 0 :=
    near_eq (show (1:ℝ)/4 < 1/2 by norm_num) (by rw [l.1]; norm_num)
  have w : near (Test.G.level a z) = 0 := by
    unfold charge minus plus threshold at u
    split_ifs at u <;> omega
  obtain ⟨k,hk⟩ := s.close z m e.le
  have a₀ := near_eq (show (1:ℝ)/4 < 1/2 by norm_num) hk
  rw [← a₀,w,Int.cast_zero,sub_zero,q] at hk
  exact (le_abs_self _).trans_lt hk

theorem complementary :
    ContinuousOn (complement a) {z ∈ band b | r a z = 0} := by
  obtain ⟨n,p⟩ := s.bits h
  exact (Run.charge_cont n p).sub ((group_cont h).mono (fun _ m => ⟨s.strip m.1,m.2⟩))

end Short
end SquarePeg.SidePasting.Diagonal
