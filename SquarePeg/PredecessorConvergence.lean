import SquarePeg.Predecessor

namespace SquarePeg

theorem predecessor_sequence (L : ℝ → ℝ) (b : ℝ)
    (hb : 0 < b) (h0 : L 0 = 0) (hc : Continuous L)
    (hpos : ∀ x, 0 < x → 0 < L x) :
    ∃ a : ℕ → ℝ, a 0 = b ∧ (∀ n, 0 < a n) ∧
      (∀ n, a (n+1)+L (a (n+1))=a n) ∧
      Filter.Tendsto a Filter.atTop (nhds 0) := by
  classical
  have hex : ∀ x : {x : ℝ // 0 < x}, ∃ y : ℝ,
      0 < y ∧ y < x.val ∧ y+L y=x.val := by
    intro x
    exact predecessor_exists L x.val x.property h0 (hpos _ x.property) hc
  let step (x : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} :=
    ⟨Classical.choose (hex x), (Classical.choose_spec (hex x)).1⟩
  let u : ℕ → {x : ℝ // 0 < x} := fun n => Nat.rec ⟨b,hb⟩ (fun _ x => step x) n
  let a : ℕ → ℝ := fun n => (u n).val
  have hstep : ∀ n, a (n+1) < a n ∧ a (n+1)+L (a (n+1))=a n := by
    intro n
    exact (Classical.choose_spec (hex (u n))).2
  have hp : ∀ n, 0 < a n := fun n => (u n).property
  have hm : Antitone a := antitone_nat_of_succ_le (fun n => le_of_lt (hstep n).1)
  have hbounded : BddBelow (Set.range a) := ⟨0, by
    rintro x ⟨n,rfl⟩
    exact le_of_lt (hp n)⟩
  have ht := tendsto_atTop_ciInf hm hbounded
  have hz : 0 ≤ iInf a := le_ciInf (fun n => le_of_lt (hp n))
  have he := predecessor_limit_zero a L (iInf a) (fun n => (hstep n).2) ht hc hz hpos
  rw [he] at ht
  exact ⟨a,rfl,hp,fun n => (hstep n).2,ht⟩

theorem log_budget_noncollapse (w : ℕ → ℝ) (B : ℝ)
    (hw : ∀ n, 0 < w n)
    (hlim : Filter.Tendsto w Filter.atTop (nhds 0))
    (hbudget : ∀ n, Real.log (w 0)-Real.log (w n) ≤ B) : False := by
  have hp : 0 < Real.exp (Real.log (w 0)-B) := Real.exp_pos _
  have he := (tendsto_order.1 hlim).2 _ hp
  obtain ⟨n, hn⟩ := he.exists
  have hh : Real.log (w 0)-B ≤ Real.log (w n) := by
    linarith only [hbudget n]
  have hlow := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (hw n)] at hlow
  exact (not_lt_of_ge hlow) hn

end SquarePeg
