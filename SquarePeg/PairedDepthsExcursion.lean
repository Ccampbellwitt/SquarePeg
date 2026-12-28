import SquarePeg.PairedDepthsBetweenRetreats
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A rectangle comparison for an action with two graph derivatives

On a fixed shift write v for the first inner mark and z for its outer
partner. An extremum over a rectangle is enough to compare the two
critical values even when the graph between them has unbounded variation.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

structure GraphAction (J : ℝ → ℝ → ℝ) (M R : ℝ → ℝ) : Prop where
  cont : Continuous fun p : ℝ × ℝ => J p.1 p.2
  graph : Continuous M
  first : ∀ x z, HasDerivAt (fun v => J v z) (z-M x) x
  second : ∀ x z, HasDerivAt (J x) (x-R z) z

namespace GraphAction

variable {J : ℝ → ℝ → ℝ} {M R : ℝ → ℝ} {a b u v : ℝ}

private theorem max_direction {F : ℝ → ℝ} {x y d : ℝ}
    (h : IsMaxOn F (Icc a b) x) (f : HasDerivAt F d x)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : (y-x)*d ≤ 0 := by
  have n := h.localize.hasFDerivWithinAt_nonpos f.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (𝕜 := ℝ) a b).segment_subset hx hy))
  simpa using n

/-- In a strip strictly below M(b), with M(a) the starting level, a
maximum can only occur on the lower edge. -/
theorem lower_max (d : GraphAction J M R) (ab : a < b)
    (neg : ∀ x ∈ Ioo a b, x < R (M x))
    (lo : M a ≤ u) (uv : u < v) (hi : v < M b)
    {x z : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc u v)
    (top : IsMaxOn (fun p : ℝ × ℝ => J p.1 p.2) (Icc a b ×ˢ Icc u v) (x,z)) :
    z = u := by
  by_contra ne
  have uz := hz.1.lt_of_ne (Ne.symm ne)
  have hm : IsMaxOn (fun y => J y z) (Icc a b) x := fun _ h => top (show (_,z) ∈ _ from ⟨h,hz⟩)
  have vm : IsMaxOn (J x) (Icc u v) z := fun _ h => top (show (x,_) ∈ _ from ⟨hx,h⟩)
  have left := max_direction hm (d.first _ _) hx (left_mem_Icc.mpr ab.le)
  have right := max_direction hm (d.first _ _) hx (right_mem_Icc.mpr ab.le)
  have down := max_direction vm (d.second _ _) hz (left_mem_Icc.mpr uv.le)
  have ax : a < x := by
    refine hx.1.lt_of_ne ?_
    rintro rfl
    exact (mul_pos (sub_pos.mpr ab) (sub_pos.mpr (lo.trans_lt uz))).not_le right
  have xb : x < b := by
    refine hx.2.lt_of_ne ?_
    rintro rfl
    exact (mul_pos_of_neg_of_neg (sub_neg.mpr ax) (sub_neg.mpr (hz.2.trans_lt hi))).not_le left
  have eq : z = M x := by
    rcases lt_trichotomy z (M x) with lt|eq|gt
    · exact False.elim ((mul_pos_of_neg_of_neg (sub_neg.mpr ax) (sub_neg.mpr lt)).not_le left)
    · exact eq
    exact False.elim ((mul_pos (sub_pos.mpr xb) (sub_pos.mpr gt)).not_le right)
  rw [eq] at down uz
  exact (mul_pos_of_neg_of_neg (sub_neg.mpr uz) (sub_neg.mpr (neg x ⟨ax,xb⟩))).not_le down

/-- The maximum over the inner mark drops strictly with the outer level. -/
theorem max_drop (d : GraphAction J M R) (ab : a < b)
    (neg : ∀ x ∈ Ioo a b, x < R (M x))
    (lo : M a ≤ u) (uv : u < v) (hi : v < M b) :
    ∃ x ∈ Icc a b, ∀ y ∈ Icc a b, J y v < J x u := by
  have ha := left_mem_Icc.mpr ab.le
  have hu := left_mem_Icc.mpr uv.le
  have hv := right_mem_Icc.mpr uv.le
  obtain ⟨⟨x,z⟩,⟨hx,hz⟩,top⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show (Icc a b ×ˢ Icc u v).Nonempty from ⟨(a,u),ha,hu⟩) d.cont.continuousOn
  change x ∈ Icc a b at hx
  change z ∈ Icc u v at hz
  obtain rfl := d.lower_max ab neg lo uv hi hx hz top
  refine ⟨x,hx,?_⟩
  intro y hy
  refine lt_of_le_of_ne (top (show (y,v) ∈ _ from ⟨hy,hv⟩)) ?_
  intro eq
  exact uv.ne' (d.lower_max ab neg lo uv hi hy hv
    (fun _ h => (top h).trans_eq eq.symm))

theorem first_bound (d : GraphAction J M R) (root : R (M a) = a)
    (neg : ∀ x ∈ Ioo a b, x < R (M x)) (ord : M a < M b)
    {x : ℝ} (hx : x ∈ Icc a b) : J x (M a) ≤ J a (M a) := by
  have c : Continuous fun w => J w (M a) := d.cont.comp (continuous_id.prodMk continuous_const)
  rcases hx.1.eq_or_lt with rfl|ax
  · exact le_rfl
  obtain ⟨w,hw,eq⟩ := exists_hasDerivAt_eq_slope _ (fun v => M a - M v)
    ax c.continuousOn (fun v _ => d.first v _)
  have le : M a ≤ M w := by
    by_contra! lt
    obtain ⟨r,hr,k⟩ := intermediate_value_Icc (hw.2.le.trans hx.2) d.graph.continuousOn
      (show M a ∈ Icc (M w) (M b) from ⟨lt.le,ord.le⟩)
    have ar := hw.1.trans_le hr.1
    have rb := hr.2.lt_of_ne (fun h => ord.ne (k.symm.trans (congrArg M h)))
    have n := neg r ⟨ar,rb⟩
    rw [k,root] at n
    exact n.not_le ar.le
  have t := eq.symm.trans_le (sub_nonpos.mpr le)
  have h := (div_le_iff₀ (sub_pos.mpr ax)).mp t
  simpa only [zero_mul, sub_nonpos] using h

/-- In the ascending case on a negative excursion the action strictly drops.
Use an intermediate maximum to keep strictness at the last level. -/
theorem drop (d : GraphAction J M R) (ab : a < b) (root : R (M a) = a)
    (neg : ∀ x ∈ Ioo a b, x < R (M x)) (ord : M a < M b) :
    J b (M b) < J a (M a) := by
  obtain ⟨m,am,mb⟩ := exists_between ord
  obtain ⟨x,hx,h⟩ := d.max_drop ab neg le_rfl am mb
  have c : Continuous fun w => J w m := d.cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨y,hy,k⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab.le) c.continuousOn
  have le : Icc m (M b) ⊆ {z | J b z ≤ J y m} := by
    rw [← closure_Ioo mb.ne]
    have cb : Continuous (J b) := continuous_iff_continuousAt.mpr fun z => (d.second b z).continuousAt
    apply closure_minimal _ (isClosed_le cb continuous_const)
    intro z hz
    obtain ⟨w,hw,j⟩ := d.max_drop ab neg am.le hz.1 hz.2
    exact (j b (right_mem_Icc.mpr ab.le)).le.trans (k hw)
  exact (le (right_mem_Icc.mpr mb.le)).trans_lt ((h _ hy).trans_le (d.first_bound root neg ord hx))

end GraphAction
end SquarePeg.ArcReturn.PairedDepths
end
