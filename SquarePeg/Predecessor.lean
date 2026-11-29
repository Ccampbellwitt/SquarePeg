import Mathlib
import SquarePeg.ContactExistence

namespace SquarePeg

theorem predecessor_exists (L : ℝ → ℝ) (b : ℝ)
    (hb : 0 < b) (h0 : L 0 = 0) (hL : 0 < L b)
    (hc : Continuous L) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ a+L a=b := by
  let P : ℝ → ℝ := fun a => a+L a
  have hp : Continuous P := continuous_id.add hc
  have hm : b ∈ Set.Icc (P 0) (P b) := by
    constructor <;> dsimp [P] <;> linarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (le_of_lt hb) hp.continuousOn hm
  change a+L a=b at he
  have ha0 : 0 < a := by
    by_contra hn
    have hz : a=0 := le_antisymm (le_of_not_gt hn) ha.1
    rw [hz,h0] at he
    linarith
  have hab : a < b := by
    by_contra hn
    have hz : a=b := le_antisymm ha.2 (le_of_not_gt hn)
    rw [hz] at he
    linarith
  exact ⟨a,ha0,hab,he⟩

theorem predecessor_strictMono (L : ℝ → ℝ) (C : ℝ)
    (hC : C < 1)
    (hL : ∀ a b, |L a-L b| ≤ C*|a-b|) :
    StrictMono (fun a => a+L a) := by
  intro a b hab
  have h := hL a b
  rw [abs_of_neg (sub_neg.mpr hab)] at h
  have hh := (abs_le.mp h).2
  have hp := mul_pos (sub_pos.mpr hC) (sub_pos.mpr hab)
  dsimp
  nlinarith only [hh,hp]

theorem predecessor_budget (a : ℕ → ℝ) (L : ℝ → ℝ)
    (h : ∀ n, a (n+1)+L (a (n+1))=a n) (N : ℕ) :
    (∑ n ∈ Finset.range N, L (a (n+1))) = a 0-a N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    linarith only [h N]

theorem predecessor_limit_zero (a : ℕ → ℝ) (L : ℝ → ℝ) (z : ℝ)
    (h : ∀ n, a (n+1)+L (a (n+1))=a n)
    (ha : Filter.Tendsto a Filter.atTop (nhds z))
    (hc : Continuous L) (hz : 0 ≤ z)
    (hpos : ∀ x, 0 < x → 0 < L x) : z=0 := by
  have hs : Filter.Tendsto (fun n : ℕ => a (n+1)) Filter.atTop (nhds z) :=
    ha.comp (by
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [Filter.eventually_ge_atTop b] with n hn
      omega)
  have hl : Filter.Tendsto (fun n : ℕ => L (a (n+1))) Filter.atTop (nhds (L z)) :=
    hc.continuousAt.tendsto.comp hs
  have ht := hs.add hl
  have he : (fun n : ℕ => a (n+1)+L (a (n+1))) = a := funext h
  rw [he] at ht
  have hh := tendsto_nhds_unique ht ha
  have hzero : L z = 0 := by linarith only [hh]
  by_cases heq : z = 0
  · exact heq
  · have hp := hpos z (lt_of_le_of_ne hz (Ne.symm heq))
    linarith only [hp,hzero]

end SquarePeg
