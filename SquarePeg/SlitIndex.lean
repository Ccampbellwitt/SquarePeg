import SquarePeg.BandLift
import SquarePeg.AlignedIncidence
import Mathlib.Topology.Instances.Int

/-!
# The index on a family of slits

For a moving tail E, a base point C off it and a displaced test Z,
use the direction of (E − Z)/(E − C), running from the remote cut
to the anchor. Its change relative to the two principal endpoint
angles is an integer number of turns. The construction works on
an arbitrary parameter space, including a disconnected weak sign set.
-/

namespace SquarePeg.SlitIndex
open Set AlignedIncidence Exchange
open scoped unitInterval Real

/-- Read a continuous angle from the initial principal argument. -/
def Reading (f : I → ℂ) (n : ℤ) : Prop :=
  ∃ l : I → ℝ, Continuous l ∧ (∀ t, Circle.exp (l t) = bearing (f t)) ∧
    l 0 = (f 0).arg ∧ l 1 = (f 1).arg + n * (2 * π)

private theorem continuous_integer {X : Type*} [TopologicalSpace X] {n : X → ℤ}
    {v : X → ℝ} (hv : Continuous v) (eq : ∀ x, v x = (n x : ℝ) * (2 * π)) :
    Continuous n := by
  apply Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuous_iff.mpr
  have h : (Int.cast : ℤ → ℝ) ∘ n = fun x => v x / (2 * π) := by
    funext x
    rw [eq, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) * π ≠ 0)]
    rfl
  rw [h]
  exact hv.div_const _

theorem Reading.unique {f : I → ℂ} {m n : ℤ} (hm : Reading f m)
    (hn : Reading f n) : m = n := by
  obtain ⟨l,hl,el,l0,l1⟩ := hm
  obtain ⟨k,hk,ek,k0,k1⟩ := hn
  have a (t : I) : ∃ j : ℤ, (l - k) t = j * (2 * π) := by
    apply Circle.exp_eq_one.mp
    rw [Pi.sub_apply,Circle.exp_sub,el,ek,div_self']
  choose j hj using a
  have eq : j 1 = j 0 :=
    isPreconnected_univ.constant (continuous_integer (hl.sub hk) hj).continuousOn
      (mem_univ _) (mem_univ _)
  have hh : (l - k) 1 = (l - k) 0 := by rw [hj, hj, eq]
  simp only [Pi.sub_apply,l1,k1,l0,k0,sub_self,sub_eq_zero,add_right_inj] at hh
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) hh

theorem Reading.of_slit {f : I → ℂ} (hf : Continuous f)
    (hs : ∀ t, f t ∈ Complex.slitPlane) : Reading f 0 := by
  refine ⟨fun t => (f t).arg,continuous_iff_continuousAt.mpr ?_,fun _ => rfl,rfl,by simp⟩
  intro t
  exact ContinuousAt.comp' (f := f) (x := t)
    (Complex.continuousAt_arg (hs t)) hf.continuousAt

/-- A continuous family gives a continuous integer reading. Only the
two ends must avoid the polar cut, and the intermediate values may
cross it arbitrarily often. -/
theorem reading_family {X : Type*} [TopologicalSpace X]
    (f : X × I → ℂ) (hf : Continuous f) (hn : ∀ p, f p ≠ 0)
    (h0 : ∀ x, f (x,0) ∈ Complex.slitPlane)
    (h1 : ∀ x, f (x,1) ∈ Complex.slitPlane) :
    ∃ n : X → ℤ, Continuous n ∧ ∀ x, Reading (fun t => f (x,t)) (n x) := by
  have e (t : I) (ht : ∀ x, f (x,t) ∈ Complex.slitPlane) :
      Continuous (fun x => (f (x,t)).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp' (f := fun s => f (s,t)) (x := x)
      (Complex.continuousAt_arg (ht x)) (hf.comp (continuous_id.prodMk continuous_const)).continuousAt
  let g (p : X × I) := bearing (f p) / bearing (f (p.1,0))
  have hg : Continuous g := (continuous_bearing hf hn).div'
    ((continuous_bearing hf hn).comp (continuous_fst.prodMk continuous_const))
  obtain ⟨l,hl,el,l0,lc⟩ := path_family_lift g hg (by simp [g])
  let v (x : X) := l x 1 + (f (x,0)).arg - (f (x,1)).arg
  have ev (x : X) : ∃ n : ℤ, v x = n * (2 * π) := by
    apply Circle.exp_eq_one.mp
    unfold v
    rw [Circle.exp_sub,Circle.exp_add,el]
    unfold g bearing
    rw [div_mul_cancel,div_self']
  choose n eq using ev
  refine ⟨n,continuous_integer ((lc.add (e 0 h0)).sub (e 1 h1)) eq,fun x => ?_⟩
  refine ⟨fun t => l x t + (f (x,0)).arg,(hl x).add continuous_const,?_,?_,?_⟩
  · intro t
    rw [Circle.exp_add,el]
    exact div_mul_cancel _ _
  · simp [l0]
  · exact (sub_eq_iff_eq_add'.mp (eq x))

/-- The actual ratio for the moving tail. The test may already have
been shifted to the prescribed side in a chart. -/
theorem tail_index {X : Type*} [TopologicalSpace X]
    (E : X × I → ℂ) (C Z : X → ℂ)
    (he : Continuous E) (hc : Continuous C) (hz : Continuous Z)
    (ec : ∀ p, E p ≠ C p.1) (ez : ∀ p, E p ≠ Z p.1)
    (ends : ∀ x, ∀ t ∈ ({0,1} : Set I),
      (E (x,t) - Z x) / (E (x,t) - C x) ∈ Complex.slitPlane) :
    ∃ n : X → ℤ, Continuous n ∧
      ∀ x, Reading (fun t => (E (x,t) - Z x) / (E (x,t) - C x)) (n x) := by
  exact reading_family (fun p => (E p - Z p.1) / (E p - C p.1))
    ((he.sub (hz.comp continuous_fst)).div (he.sub (hc.comp continuous_fst))
        (fun p => sub_ne_zero.mpr (ec p)))
    (fun p => div_ne_zero (sub_ne_zero.mpr (ez p)) (sub_ne_zero.mpr (ec p)))
    (fun x => ends x 0 (by simp)) (fun x => ends x 1 (by simp))

/-- At a last exit the entire tail stays farther from the base point
than the displaced prediction. The quotient stays in the right half-plane. -/
theorem last_exit_zero {E : I → ℂ} {C Z : ℂ} {n : ℤ} (he : Continuous E)
    (far : ∀ t, ‖Z - C‖ < ‖E t - C‖)
    (read : Reading (fun t => (E t - Z) / (E t - C)) n) : n = 0 := by
  have ne (t : I) : E t - C ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (far t))
  apply read.unique
  apply Reading.of_slit ((he.sub continuous_const).div (he.sub continuous_const) ne)
  intro t
  have hh : ‖(Z - C) / (E t - C)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (ne t))]
    exact far t
  have eq : (E t - Z) / (E t - C) = 1 - (Z - C) / (E t - C) := by
    rw [← div_self (ne t), ← sub_div, sub_sub_sub_cancel_right]
  apply Complex.mem_slitPlane_iff.mpr
  left
  change 0 < ((E t - Z) / (E t - C)).re
  rw [eq, Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hh)

/-- Opposite readings on the axes of a punctured rectangle force a
violation on *each* sufficiently near fiber, in both directions. The
witnesses can be confined to any prescribed smaller rectangle. -/
theorem fiber_violation {W : Set (ℝ × ℝ)} {U V : ℝ} (N : ℝ × ℝ → ℤ)
    (hc : ContinuousOn N W)
    (left : Ioc 0 U ×ˢ {0} ⊆ W) (right : {0} ×ˢ Ioc 0 V ⊆ W)
    (diff : N (U,0) ≠ N (0,V)) (u v : ℝ) (hu : u ∈ Ioc 0 U) (hv : v ∈ Ioc 0 V) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ u ∧ δ ≤ v ∧
      (∀ x ∈ Ioo 0 δ, ∃ y ∈ Ioc 0 v, (x,y) ∉ W) ∧
      (∀ y ∈ Ioo 0 δ, ∃ x ∈ Ioc 0 u, (x,y) ∉ W) := by
  have a (x : ℝ) (hx : x ∈ Ioc 0 U) : N (x,0) = N (U,0) :=
    (isPreconnected_Ioc.prod isPreconnected_singleton).constant
      (hc.mono left) ⟨hx,rfl⟩ ⟨⟨hx.1.trans_le hx.2,le_rfl⟩,rfl⟩
  have b (y : ℝ) (hy : y ∈ Ioc 0 V) : N (0,y) = N (0,V) :=
    (isPreconnected_singleton.prod isPreconnected_Ioc).constant
      (hc.mono right) ⟨rfl,hy⟩ ⟨rfl,hy.1.trans_le hy.2,le_rfl⟩
  obtain ⟨d,hd,nearU⟩ := Metric.continuousWithinAt_iff.mp
    (hc (u,0) (left ⟨hu,rfl⟩)) 1 zero_lt_one
  obtain ⟨e,he,nearV⟩ := Metric.continuousWithinAt_iff.mp
    (hc (0,v) (right ⟨rfl,hv⟩)) 1 zero_lt_one
  let δ := min (min u v) (min d e)
  have du : δ ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have dv : δ ≤ v := (min_le_left _ _).trans (min_le_right _ _)
  have dd : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have de : δ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min (lt_min hu.1 hv.1) (lt_min hd he),du,dv,?_,?_⟩
  · intro x hx
    apply Classical.byContradiction
    intro covered
    push_neg at covered
    have hxu : x ∈ Ioc 0 U := ⟨hx.1,hx.2.le.trans (du.trans hu.2)⟩
    have line : {x} ×ˢ Icc 0 v ⊆ W := by
      rintro ⟨w,y⟩ ⟨hw,hy⟩
      obtain rfl : w = x := hw
      change y ∈ Icc 0 v at hy
      rcases hy.1.eq_or_lt with h|h
      · subst y
        exact left ⟨hxu,rfl⟩
      exact covered y ⟨h,hy.2⟩
    have eq : N (x,0) = N (x,v) :=
      (isPreconnected_singleton.prod isPreconnected_Icc).constant
        (hc.mono line) ⟨rfl,le_rfl,hv.1.le⟩ ⟨rfl,hv.1.le,le_rfl⟩
    have near : N (x,v) = N (0,v) := by
      apply Classical.byContradiction
      intro h
      apply not_lt.mpr (Int.pairwise_one_le_dist h)
      apply nearV (line (a := (x,v)) ⟨rfl,hv.1.le,le_rfl⟩)
      simp [Prod.dist_eq,Real.dist_eq,abs_of_pos hx.1,hx.1.le,hx.2.trans_le de,he]
    exact diff (by rw [← a x hxu,eq,near,b v hv])
  · intro y hy
    apply Classical.byContradiction
    intro covered
    push_neg at covered
    have hyv : y ∈ Ioc 0 V := ⟨hy.1,hy.2.le.trans (dv.trans hv.2)⟩
    have line : Icc 0 u ×ˢ {y} ⊆ W := by
      rintro ⟨x,w⟩ ⟨hx,hw⟩
      obtain rfl : w = y := hw
      change x ∈ Icc 0 u at hx
      rcases hx.1.eq_or_lt with h|h
      · subst x
        exact right ⟨rfl,hyv⟩
      exact covered x ⟨h,hx.2⟩
    have eq : N (0,y) = N (u,y) :=
      (isPreconnected_Icc.prod isPreconnected_singleton).constant
        (hc.mono line) ⟨⟨le_rfl,hu.1.le⟩,rfl⟩ ⟨⟨hu.1.le,le_rfl⟩,rfl⟩
    have near : N (u,y) = N (u,0) := by
      apply Classical.byContradiction
      intro h
      apply not_lt.mpr (Int.pairwise_one_le_dist h)
      apply nearU (line (a := (u,y)) ⟨⟨hu.1.le,le_rfl⟩,rfl⟩)
      simp [Prod.dist_eq,Real.dist_eq,abs_of_pos hy.1,hy.1.le,hy.2.trans_le dd,hd]
    exact diff (by rw [← b y hyv,eq,near,a u hu])

/-- Combine the moving tail with the two axes. Only one radius comparison
is needed on the first axis, and only one nonzero reading on the second.
The sign locus W itself need not be locally connected or open. -/
theorem slit_passage {W : Set (ℝ × ℝ)} {U V : ℝ}
    (left : Ioc 0 U ×ˢ {0} ⊆ W) (right : {0} ×ˢ Ioc 0 V ⊆ W)
    (E : (ℝ × ℝ) × I → ℂ) (C Z : ℝ × ℝ → ℂ)
    (he : ContinuousOn E (W ×ˢ univ)) (hc : ContinuousOn C W) (hz : ContinuousOn Z W)
    (ec : ∀ x ∈ W, ∀ t, E (x,t) ≠ C x) (ez : ∀ x ∈ W, ∀ t, E (x,t) ≠ Z x)
    (ends : ∀ x ∈ W, ∀ t ∈ ({0,1} : Set I),
      (E (x,t) - Z x) / (E (x,t) - C x) ∈ Complex.slitPlane)
    (far : ∀ t, ‖Z (U,0) - C (U,0)‖ < ‖E ((U,0),t) - C (U,0)‖)
    {k : ℤ} (hk : k ≠ 0)
    (read : Reading (fun t => (E ((0,V),t) - Z (0,V)) / (E ((0,V),t) - C (0,V))) k)
    (u v : ℝ) (hu : u ∈ Ioc 0 U) (hv : v ∈ Ioc 0 V) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ u ∧ δ ≤ v ∧
      (∀ x ∈ Ioo 0 δ, ∃ y ∈ Ioc 0 v, (x,y) ∉ W) ∧
      (∀ y ∈ Ioo 0 δ, ∃ x ∈ Ioc 0 u, (x,y) ∉ W) := by
  have cont : Continuous (fun p : W × I => E (p.1.val,p.2)) :=
    he.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  obtain ⟨n,hn,rd⟩ := tail_index _ _ _ cont
    (continuousOn_iff_continuous_restrict.mp hc) (continuousOn_iff_continuous_restrict.mp hz)
    (fun p => ec _ p.1.property p.2) (fun p => ez _ p.1.property p.2)
    (fun x => ends _ x.property)
  let N := Function.extend (Subtype.val : W → ℝ × ℝ) n (fun _ => 0)
  have res (x : W) : N x = n x := Subtype.val_injective.extend_apply n _ x
  have cn : ContinuousOn N W := by
    rw [continuousOn_iff_continuous_restrict, show W.restrict N = n from funext res]
    exact hn
  apply fiber_violation N cn left right _ u v hu hv
  let x : W := ⟨(U,0),left ⟨⟨hu.1.trans_le hu.2,le_rfl⟩,rfl⟩⟩
  let y : W := ⟨(0,V),right ⟨rfl,hv.1.trans_le hv.2,le_rfl⟩⟩
  have cx : Continuous (fun t => E ((U,0),t)) :=
    cont.comp ((continuous_const (y := x)).prodMk continuous_id)
  have zero : n x = 0 := last_exit_zero cx far (rd x)
  have eq : n y = k := Reading.unique (rd y) read
  change N x ≠ N y
  rw [res,res,zero,eq]
  exact hk.symm

end SquarePeg.SlitIndex
