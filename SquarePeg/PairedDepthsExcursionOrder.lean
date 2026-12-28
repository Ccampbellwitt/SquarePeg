import SquarePeg.PairedDepthsExcursion

/-! # Orienting the comparison for all four signs -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.GraphAction
open Set

variable {J : ℝ → ℝ → ℝ} {M R : ℝ → ℝ} {a b : ℝ}

theorem reverse_outer (d : GraphAction J M R) :
    GraphAction (fun x z => -J x (-z)) (-M) (fun z => R (-z)) where
  cont := (d.cont.comp (continuous_fst.prodMk continuous_snd.neg)).neg
  graph := d.graph.neg
  first x z := by
    convert (d.first x (-z)).neg using 1
    simp only [Pi.neg_apply]
    ring
  second x z := by
    convert ((d.second x (-z)).comp z (hasDerivAt_id' z).neg).neg using 1
    ring

theorem reverse_inner (d : GraphAction J M R) :
    GraphAction (fun x z => -J (-x) z) (fun x => M (-x)) (-R) where
  cont := (d.cont.comp (continuous_fst.neg.prodMk continuous_snd)).neg
  graph := d.graph.comp continuous_neg
  first x z := by
    convert ((d.first (-x) z).comp x (hasDerivAt_id' x).neg).neg using 1
    ring
  second x z := by
    convert (d.second (-x) z).neg using 1
    simp only [Pi.neg_apply]
    ring

theorem negative_order (d : GraphAction J M R) (ab : a < b)
    (ra : R (M a) = a) (rb : R (M b) = b) (neg : ∀ x ∈ Ioo a b, x < R (M x)) :
    (J b (M b) - J a (M a)) * (M b - M a) < 0 := by
  rcases lt_trichotomy (M a) (M b) with up|eq|down
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (d.drop ab ra neg up)) (sub_pos.mpr up)
  · exact False.elim (ab.ne (ra.symm.trans ((congrArg R eq).trans rb)))
  have ord := d.reverse_outer.drop ab (by simpa using ra)
    (by simpa using neg) (neg_lt_neg down)
  simp only [Pi.neg_apply,neg_neg,neg_lt_neg_iff] at ord
  exact mul_neg_of_pos_of_neg (sub_pos.mpr ord) (sub_neg.mpr down)

theorem positive_order (d : GraphAction J M R) (ab : a < b)
    (ra : R (M a) = a) (rb : R (M b) = b) (pos : ∀ x ∈ Ioo a b, R (M x) < x) :
    0 < (J b (M b) - J a (M a)) * (M b - M a) := by
  have ord := d.reverse_inner.negative_order (neg_lt_neg ab) (by simp [rb]) (by simp [ra])
    (fun x hx => by
      have p := pos (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
      simp only [Pi.neg_apply]
      linarith only [p])
  simp only [neg_neg] at ord
  linarith only [ord]

end SquarePeg.ArcReturn.PairedDepths.GraphAction
end
