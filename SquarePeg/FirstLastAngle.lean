import SquarePeg.StripLift

/-!
# A swap gains exactly half a turn in one orientation

Start a periodic Jordan parametrization on a supporting vertical
line. The first and last crossings of an intermediate parallel
line give three segments in the open strip. Their directions stay
in specified closed semicircles, including any returns to the support.
This computes the real lift increment without a smooth approximation.
-/

noncomputable section
namespace SquarePeg.ChordAngle
open Set Real AlignedIncidence

/-- First and last hits bounding an excursion above an intermediate level. -/
theorem outer_hits {f : ℝ → ℝ} (hf : Continuous f) {L t : ℝ}
    (ht : t ∈ Ioo 0 L) (eq : f L = f 0) (high : f 0 < f t) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < L ∧ f a = f b ∧
      (∀ s ∈ Icc 0 a, f s ≤ f a) ∧ (∀ u ∈ Icc b L, f u ≤ f b) := by
  obtain ⟨c,l,r⟩ := exists_between high
  let A := Icc 0 L ∩ {p | f p = c}
  have ca : IsCompact A := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc ht.1.le hf.continuousOn
    (show c ∈ Icc (f 0) (f t) from ⟨l.le,r.le⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' ht.2.le hf.continuousOn
    (show c ∈ Icc (f L) (f t) from ⟨eq.trans_le l.le,r.le⟩)
  have mx : x ∈ A := ⟨⟨hx.1,hx.2.trans ht.2.le⟩,ex⟩
  have my : y ∈ A := ⟨⟨ht.1.le.trans hy.1,hy.2⟩,ey⟩
  obtain ⟨a,ma,small⟩ := ca.exists_isLeast ⟨x,mx⟩
  obtain ⟨b,mb,big⟩ := ca.exists_isGreatest ⟨x,mx⟩
  have ea : f a = c := ma.2
  have eb : f b = c := mb.2
  have at' : a < t := lt_of_le_of_ne ((small mx).trans hx.2)
    (by intro h; subst a; exact r.ne ea.symm)
  refine ⟨a,b,lt_of_le_of_ne ma.1.1 ?_,at'.trans_le (hy.1.trans (big my)),
    lt_of_le_of_ne mb.1.2 ?_,ea.trans eb.symm,?_,?_⟩
  · intro e
    rw [← e] at ea
    exact l.ne ea
  · intro e
    rw [e,eq] at eb
    exact l.ne eb
  · intro s hs
    apply le_of_not_gt
    intro h
    obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hs.1 hf.continuousOn
      (show c ∈ Icc (f 0) (f s) from ⟨l.le,ea ▸ h.le⟩)
    have k := small (show u ∈ A from ⟨⟨hu.1,hu.2.trans (hs.2.trans ma.1.2)⟩,eu⟩)
    exact h.ne (congrArg f (le_antisymm (k.trans hu.2) hs.2))
  · intro u hu
    apply le_of_not_gt
    intro h
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc' hu.2 hf.continuousOn
      (show c ∈ Icc (f L) (f u) from ⟨eq.trans_le l.le,eb ▸ h.le⟩)
    have k := big (show s ∈ A from ⟨⟨mb.1.1.trans (hu.1.trans hs.1),hs.2⟩,es⟩)
    exact h.ne (congrArg f (le_antisymm hu.1 (hs.1.trans k)))

private theorem right_arg {X : Type*} [TopologicalSpace X] {A : Set X}
    {v : X → ℂ} (hv : Continuous v) (ne : ∀ p ∈ A, v p ≠ 0)
    (right : ∀ p ∈ A, 0 ≤ (v p).re) :
    ContinuousOn (fun x => Complex.arg (v x)) A := by
  intro x hx
  have slit : v x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases (right _ hx).eq_or_lt with e|h
    · exact .inr (fun k => ne _ hx (Complex.ext e.symm k))
    · exact .inl h
  exact (ContinuousAt.comp' (Complex.continuousAt_arg slit) hv.continuousAt).continuousWithinAt

private theorem shift_eq {X : Type*} [TopologicalSpace X] {A : Set X}
    (c : IsPreconnected A) {T U : X → ℝ} (ht : ContinuousOn T A) (hu : ContinuousOn U A)
    (e : ∀ p ∈ A, Circle.exp (T p) = Circle.exp (U p)) {p q} (hp : p ∈ A) (hq : q ∈ A) :
    T p - U p = T q - U q := by
  apply (T2Space.isSeparatedMap Circle.exp).eqOn_of_comp_eqOn
    isLocalHomeomorph_circleExp.isLocallyInjective c (ht.sub hu)
    (continuousOn_const (c := T q - U q)) _ hq rfl hp
  intro x hx
  simp only [Function.comp_apply,Circle.exp_sub,e x hx,e q hq,div_self']

variable {γ : ℝ → ℂ} {T : ℝ × ℝ → ℝ}

private theorem first_last (hc : Continuous γ) (per : Function.Periodic γ (2*π))
    (sep : ∀ p ∈ strip, chord γ p ≠ 0) (low : ∀ x, (γ 0).re ≤ (γ x).re)
    (ht : ContinuousOn T strip) (he : ∀ p ∈ strip, Circle.exp (T p) = bearing (chord γ p))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 2*π)
    (eq : (γ a).re = (γ b).re)
    (lo : ∀ s ∈ Icc 0 a, (γ s).re ≤ (γ a).re)
    (hi : ∀ u ∈ Icc b (2*π), (γ u).re ≤ (γ b).re) :
    T (a,2*π) - T (0,a) = π ∨ T (a,2*π) - T (0,a) = -π := by
  let A := ({0} : Set ℝ) ×ˢ Icc a b ∪ Icc 0 a ×ˢ ({b} : Set ℝ)
  let B := ({a} : Set ℝ) ×ˢ Icc b (2*π)
  have cA : IsPreconnected A := IsPreconnected.union (0,b)
    ⟨rfl,hab.le,le_rfl⟩ ⟨⟨le_rfl,ha.le⟩,rfl⟩
    (isPreconnected_singleton.prod isPreconnected_Icc)
    (isPreconnected_Icc.prod isPreconnected_singleton)
  have cB : IsPreconnected B := isPreconnected_singleton.prod isPreconnected_Icc
  have subA : A ⊆ strip := by
    rintro ⟨s,t⟩ (⟨rfl,h,j⟩|⟨⟨h,j⟩,rfl⟩) <;>
      simp only [strip,mem_setOf_eq] <;> constructor <;> linarith
  have subB : B ⊆ strip := by
    rintro ⟨s,t⟩ ⟨rfl,h,j⟩
    simp only [strip,mem_setOf_eq]
    constructor <;> linarith
  have onA : ∀ p ∈ A, 0 ≤ (chord γ p).re := by
    rintro ⟨s,t⟩ (⟨rfl,h,j⟩|⟨⟨h,j⟩,rfl⟩)
    · exact sub_nonneg.mpr (low t)
    · exact sub_nonneg.mpr ((lo s ⟨h,j⟩).trans_eq eq)
  have onB : ∀ p ∈ B, 0 ≤ (-chord γ p).re := by
    rintro ⟨s,t⟩ ⟨rfl,h,j⟩
    simp only [chord,Complex.neg_re,Complex.sub_re]
    linarith [hi t ⟨h,j⟩]
  have a1 := shift_eq cA (ht.mono subA)
    (right_arg (chord_cont hc) (fun _ h => sep _ (subA h)) onA)
    (fun _ h => he _ (subA h)) (show (0,a) ∈ A from .inl ⟨rfl,le_rfl,hab.le⟩)
    (show (a,b) ∈ A from .inr ⟨⟨ha.le,le_rfl⟩,rfl⟩)
  have be (p) (h : p ∈ B) :
      Circle.exp (T p - π) = Circle.exp (Complex.arg (-chord γ p)) := by
    rw [Circle.exp_sub,he _ (subB h),div_eq_iff_eq_mul]
    apply Circle.ext
    rw [Circle.coe_mul,Circle.coe_exp π,Complex.exp_pi_mul_I,mul_neg_one]
    apply mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sep _ (subB h))))
    rw [Exchange.radial,mul_neg]
    change chord γ p = -(↑‖chord γ p‖ * (bearing (-chord γ p) : ℂ))
    rw [← norm_neg (chord γ p),Exchange.radial,neg_neg]
  have b1 := shift_eq cB ((ht.mono subB).sub continuousOn_const)
    (right_arg (chord_cont hc).neg (fun _ h => neg_ne_zero.mpr (sep _ (subB h))) onB)
    be (show (a,2*π) ∈ B from ⟨rfl,hb.le,le_rfl⟩)
    (show (a,b) ∈ B from ⟨rfl,le_rfl,hb.le⟩)
  have e : -chord γ (a,2*π) = chord γ (0,a) := by
    have p : γ (2*π) = γ 0 := by simpa using per 0
    simp [chord,p]
  rw [e] at b1
  have im : (chord γ (a,b)).im ≠ 0 := by
    intro h
    apply sep (a,b) (subB ⟨rfl,le_rfl,hb.le⟩)
    exact Complex.ext (sub_eq_zero.mpr eq.symm) h
  rcases lt_or_gt_of_ne im with h|h
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h] at b1
    right; linarith
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h] at b1
    left; linarith

/-- One sign works on the entire strip, with no additional complete turns. -/
theorem half_turn (hc : Continuous γ) (per : Function.Periodic γ (2*π))
    (sep : ∀ p ∈ strip, chord γ p ≠ 0) (low : ∀ x, (γ 0).re ≤ (γ x).re)
    (high : ∃ t ∈ Ioo (0:ℝ) (2*π), (γ 0).re < (γ t).re)
    (ht : ContinuousOn T strip) (he : ∀ p ∈ strip, Circle.exp (T p) = bearing (chord γ p)) :
    ∃ m : ℝ, (m = 1 ∨ m = -1) ∧ ∀ p ∈ strip, T (turn p) = T p + m*π := by
  obtain ⟨t,ht',h⟩ := high
  obtain ⟨a,b,ha,hab,hb,e,l,r⟩ := outer_hits (Complex.continuous_re.comp hc) ht'
    (show (γ (2*π)).re = (γ 0).re from congrArg Complex.re (by simpa using per 0)) h
  have d := first_last hc per sep low ht he ha hab hb e l r
  have swap (p) (hp : p ∈ strip) :
      T (turn p) - T p = T (a,2*π) - T (0,a) := by
    simpa only [turn,zero_add] using swap_constant per sep ht he p hp (0,a)
      (show (0,a) ∈ strip from ⟨ha,by dsimp; linarith⟩)
  rcases d with u|u
  · exact ⟨1,Or.inl rfl,fun p hp => by linarith [swap p hp]⟩
  · exact ⟨-1,Or.inr rfl,fun p hp => by linarith [swap p hp]⟩

end SquarePeg.ChordAngle
