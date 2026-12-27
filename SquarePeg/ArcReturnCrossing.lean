import SquarePeg.ArcReturnSwitchLimits

/-! Test the actual interior prediction against the actual exterior base.
A failed crossing forces a ray hit at the same gap end for every size. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
open scoped unitInterval
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def prediction (γ : Circle → ℂ) (p : DualData) := fourth (innerU γ p) (innerV γ p)
def readAt (γ : Circle → ℂ) (p : DualData) := turn γ p.1.2 (prediction γ p) p.1.1

def Central (γ : Circle → ℂ) (ρ : ℂ → ℝ) : Prop :=
  ∃ (dir : Bool) (p : DualData), p.1.1 ∈ Ioo (0:ℝ) 1 ∧ Paired γ ρ dir p ∧
    readAt γ p = π ∧ Crosses (outerA γ p) (outerB γ p) (prediction γ p) ∧
    ¬ SharesBoth (innerU γ p) (innerV γ p) (outerA γ p) (outerB γ p)

def RayMatch (γ : Circle → ℂ) (ρ : ℂ → ℝ) (direct : Bool) (g : ℝ) : Prop :=
  ∃ (dir : Bool) (p : DualData) (t : ℝ), p.1.1 = (if direct then g else 1-g) ∧
    Paired γ ρ dir p ∧ 0 < t ∧ t < g ∧
      Crosses (outerA γ p) (γ (rot p.1.2 (if direct then t else -t))) (prediction γ p)

theorem prediction_off (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    {dir : Bool} {p : DualData} (m : Paired γ ρ dir p) :
    prediction γ p ∉ range γ :=
  fun h => m.1.2.2.2.1.ne' ((bd _).mpr h)

theorem central_of_angle (c : Continuous γ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    {dir : Bool} {p : DualData} (m : Paired γ ρ dir p)
    (h : p.1.1 ∈ Ioo (0:ℝ) 1) (e : readAt γ p = π) : Central γ ρ := by
  have v : Crosses (outerA γ p) (outerB γ p) (prediction γ p) :=
    crosses_of_turn c (prediction_off bd m) e
  refine ⟨dir,p,h,m,e,v,?_⟩
  intro d
  have a : ‖outerB γ p-outerA γ p‖ ≤ ‖prediction γ p-outerA γ p‖ :=
    (switch_far m.1 d).1
  have n : outerB γ p ≠ prediction γ p := fun eq =>
    prediction_off bd m ⟨_,eq⟩
  linarith [v.2,norm_pos_iff.mpr (sub_ne_zero.mpr n)]

theorem lower_ray (c : Continuous γ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    {dir : Bool} {p : DualData} (m : Paired γ ρ dir p)
    (h : 0 < p.1.1) (e : π < readAt γ p) : RayMatch γ ρ true p.1.1 := by
  have n := prediction_off bd m
  have ct : Continuous (turn γ p.1.2 (prediction γ p)) :=
    turn_c c continuous_const continuous_const continuous_id (fun _ => n)
  have z : turn γ p.1.2 (prediction γ p) 0 < π := by
    simpa [turn,Mirror.change_const] using Real.pi_pos
  obtain ⟨t,ht,r⟩ := intermediate_value_Icc h.le ct.continuousOn
    (show π ∈ Icc (turn γ p.1.2 (prediction γ p) 0) (turn γ p.1.2 (prediction γ p) p.1.1)
      from ⟨z.le,e.le⟩)
  refine ⟨dir,p,t,rfl,m,lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_,
    crosses_of_turn c n r⟩
  · intro v; rw [← v] at r; exact z.ne r
  intro v; rw [v] at r; exact e.ne r.symm

theorem upper_ray (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    {dir : Bool} {p : DualData} (m : Paired γ ρ dir p)
    (h : p.1.1 < 1) (e : readAt γ p < π) : RayMatch γ ρ false (1-p.1.1) := by
  have n := prediction_off bd m
  have ct : Continuous (turn γ p.1.2 (prediction γ p)) :=
    turn_c c continuous_const continuous_const continuous_id (fun _ => n)
  have w : π < turn γ p.1.2 (prediction γ p) 1 := by
    rw [pos (prediction γ p) m.1.2.2.2.1]; linarith [Real.pi_pos]
  obtain ⟨t,ht,r⟩ := intermediate_value_Icc h.le ct.continuousOn
    (show π ∈ Icc (turn γ p.1.2 (prediction γ p) p.1.1) (turn γ p.1.2 (prediction γ p) 1)
      from ⟨e.le,w.le⟩)
  have a := lt_of_le_of_ne ht.1 (fun v => e.ne (by rw [← v] at r; exact r))
  have b := lt_of_le_of_ne ht.2 (fun v => w.ne (by rw [v] at r; exact r.symm))
  refine ⟨dir,p,1-t,by simp,m,by linarith,by linarith,?_⟩
  have k : rot p.1.2 (-(1-t)) = rot p.1.2 t := by
    rw [neg_sub]; exact span_end false t
  simp only [Bool.false_eq_true,if_false,k]
  exact crosses_of_turn c n r

/-- A genuine match on the open exterior base, or a fixed direction
of a second chord from A through the inner prediction, at every gap. -/
theorem cross_or_every_ray (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) :
    Central γ ρ ∨ ∃ direct : Bool, ∀ g ∈ Ioo (0:ℝ) 1, RayMatch γ ρ direct g := by
  by_cases yes : ∃ direct : Bool, ∀ g ∈ Ioo (0:ℝ) 1, RayMatch γ ρ direct g
  · exact .inr yes
  left
  push_neg at yes
  obtain ⟨a,ha,bada⟩ := yes true
  obtain ⟨b,hb,badb⟩ := yes false
  let l := min (min a (1-b)) (1/2)
  let r := max (max a (1-b)) (1/2)
  have lp : 0 < l := lt_min (lt_min ha.1 (sub_pos.mpr hb.2)) (by norm_num)
  have rp : r < 1 := max_lt (max_lt ha.2 (sub_lt_self _ hb.1)) (by norm_num)
  obtain ⟨dir,K,_,cn,hits,onto,_⟩ := pair_band c inj cr pos bd miss wrap lp
    (min_le_right _ _) (le_max_right _ _) rp
  have ma : a ∈ Icc l r := ⟨(min_le_left _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_left _ _)⟩
  have mb : 1-b ∈ Icc l r := ⟨(min_le_left _ _).trans (min_le_right _ _),
    (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨p,hp,pv⟩ := onto _ ma
  obtain ⟨q,hq,qv⟩ := onto _ mb
  have lo : readAt γ p ≤ π := by
    by_contra! e
    have k := lower_ray c bd (hits p hp).2 (pv.symm ▸ ha.1) e
    rw [pv] at k
    exact bada k
  have hi : π ≤ readAt γ q := by
    by_contra! e
    have k := upper_ray c pos bd (hits q hq).2 ((hits q hq).1.2.trans_lt rp) e
    rw [qv,sub_sub_cancel] at k
    exact badb k
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp cn
  have a0 : Continuous fun x : K => x.val.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  have u : Continuous fun x : K => x.val.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have v : Continuous fun x : K => x.val.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have cu := c.comp u
  have cv := c.comp (rot_c u v)
  have cp : Continuous fun x : K => prediction γ x.val :=
    cv.add (continuous_const.mul (cv.sub cu))
  have ct : Continuous fun x : K => readAt γ x.val :=
    turn_c c a0 cp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
      (fun x => prediction_off bd (hits _ x.property).2)
  obtain ⟨x,_,ex⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (⟨p,hp⟩ : K)) (mem_univ (⟨q,hq⟩ : K)) ct.continuousOn
    (show π ∈ Icc (readAt γ p) (readAt γ q) from ⟨lo,hi⟩)
  exact central_of_angle c bd (hits _ x.property).2
    (Icc_subset_Ioo lp rp (hits _ x.property).1) ex
end SquarePeg.ArcReturn
