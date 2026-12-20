import SquarePeg.EncounterLabel

/-!
# A single passage between scales

Two scalar tests have zeros confined to opposite sides of a band.
Where they disagree in sign there is an entire passage across the band.
-/
namespace SquarePeg.Encounter
open Set

variable {X : Type*} [MetricSpace X] {L R : X → Prop} {f g r : X → ℝ} {u v : ℝ}

def disagree (f g r : X → ℝ) (u v : ℝ) : Set X :=
  {x | r x ∈ Icc u v ∧ f x * g x ≤ 0}

private theorem mix_pos {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Icc (0:ℝ) 1) :
    0 < (1-w)*a+w*b := by
  rcases hw.1.eq_or_lt with h|h
  · simp [← h,ha]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) ha.le) (mul_pos h hb)

private theorem mix_neg {a b w : ℝ} (ha : a < 0) (hb : b < 0) (hw : w ∈ Icc (0:ℝ) 1) :
    (1-w)*a+w*b < 0 := by
  linarith [mix_pos (neg_pos.mpr ha) (neg_pos.mpr hb) hw]

theorem Links.band (d : Links L R)
    (cf : Continuous f) (cg : Continuous g) (cr : Continuous r) (uv : u < v)
    (left : ∀ x, L x → f x < 0 ∧ g x < 0)
    (right : ∀ x, R x → 0 < f x ∧ 0 < g x)
    (high : ∀ x, f x = 0 → v < r x) (low : ∀ x, g x = 0 → r x < u) :
    Links (fun x : disagree f g r u v => r x = u)
      (fun x : disagree f g r u v => r x = v) := by
  intro A B ca cb sep cov a b
  have closed : IsClosed (disagree f g r u v) :=
    (isClosed_Icc.preimage cr).inter (isClosed_le (cf.mul cg) continuous_const)
  let U := {x | r x ≤ u} ∪ Subtype.val '' A
  let V := {x | v ≤ r x} ∪ Subtype.val '' B
  have cu : IsClosed U := (isClosed_le cr continuous_const).union
    (closed.isClosedMap_subtype_val _ ca)
  have cv : IsClosed V := (isClosed_le continuous_const cr).union
    (closed.isClosedMap_subtype_val _ cb)
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    rintro x (h|⟨p,hp,rfl⟩) (k|⟨q,hq,e⟩)
    · exact not_le.mpr uv (le_trans k h)
    · subst x
      exact disjoint_left.mp sep (a q (le_antisymm h q.property.1.1)) hq
    · exact disjoint_left.mp sep hp (b p (le_antisymm p.property.1.2 k))
    · exact disjoint_left.mp sep ((Subtype.ext e : q = p).symm ▸ hp) hq
  obtain ⟨w,wu,wv,hw⟩ := exists_continuous_zero_one_of_isClosed cu cv dis
  let m := fun x => (1-w x)*f x+w x*g x
  have c : Continuous m := ((continuous_const.sub w.continuous).mul cf).add
    (w.continuous.mul cg)
  obtain ⟨x,hx⟩ := d.intermediate c (t := 0)
    (fun x h => (mix_neg (left x h).1 (left x h).2 (hw x)).le)
    (fun x h => (mix_pos (right x h).1 (right x h).2 (hw x)).le)
  unfold m at hx
  have outU (p : x ∈ U) : v < r x := high x (by simpa [show w x = 0 from wu p] using hx)
  have outV (p : x ∈ V) : r x < u := low x (by simpa [show w x = 1 from wv p] using hx)
  have mid : r x ∈ Icc u v :=
    ⟨le_of_not_gt fun e => not_le.mpr (outU (.inl e.le)) (e.le.trans uv.le),
      le_of_not_gt fun e => not_le.mpr (outV (.inl e.le)) (uv.le.trans e.le)⟩
  have sign : f x * g x ≤ 0 := by
    apply le_of_not_gt
    intro h
    rcases mul_pos_iff.mp h with ⟨p,q⟩|⟨p,q⟩
    · exact (mix_pos p q (hw x)).ne' hx
    exact (mix_neg p q (hw x)).ne hx
  let y : disagree f g r u v := ⟨x,mid,sign⟩
  rcases cov y with h|h
  · exact not_le.mpr (outU (.inr ⟨y,h,rfl⟩)) mid.2
  exact not_le.mpr (outV (.inr ⟨y,h,rfl⟩)) mid.1

end SquarePeg.Encounter
