import SquarePeg.MirrorRadial

/-! Choosing all intermediate readings in strict order on both sides. -/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

abbrev levels := Ioo (0:ℝ) 1

theorem increasing {a b : ℝ} (e : a < b) {f : ℝ → ℝ} (hf : Continuous f)
    (ha : f a = 0) (hb : f b = 1) :
    ∃ g : ℝ → ℝ, StrictMonoOn g levels ∧ ∀ s ∈ levels, g s ∈ Ioo a b ∧ f (g s) = s := by
  have test (s) (hs : s ∈ levels) :
      ∃ t ∈ Ioo a b, f t = s ∧ ∀ u ∈ Icc a b, f u = s → t ≤ u := by
    have hit : (Icc a b ∩ f ⁻¹' {s}).Nonempty := by
      obtain ⟨t,p,q⟩ := isPreconnected_Icc.intermediate_value
        (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le) hf.continuousOn
        (show s ∈ Icc (f a) (f b) by rw [ha,hb]; exact Ioo_subset_Icc_self hs)
      exact ⟨t,p,q⟩
    obtain ⟨t,⟨p,q⟩,h⟩ := (isCompact_Icc.inter_right
      (isClosed_singleton.preimage hf)).exists_isLeast hit
    change f t = s at q
    exact ⟨t,⟨p.1.lt_of_ne fun z => hs.1.ne (ha.symm.trans ((congrArg f z).trans q)),
      p.2.lt_of_ne fun z => hs.2.ne (q.symm.trans ((congrArg f z).trans hb))⟩,
      q,fun _ i j => h ⟨i,j⟩⟩
  choose! g m h p using test
  refine ⟨g,?_,fun s l => ⟨m s l,h s l⟩⟩
  intro s x t y z
  have k := (m t y).1.le
  obtain ⟨u,a',w⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr k) (right_mem_Icc.mpr k) hf.continuousOn
    (show s ∈ Icc (f a) (f (g t)) by rw [ha,h t y]; exact ⟨x.1.le,z.le⟩)
  refine ((p s x u ⟨a'.1,a'.2.trans (m t y).2.le⟩ w).trans a'.2).lt_of_ne ?_
  exact fun r => z.ne ((h s x).symm.trans ((congrArg f r).trans (h t y)))

end SquarePeg.Mirror
