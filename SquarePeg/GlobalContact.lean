import SquarePeg.ContactContinuity
import SquarePeg.LocalCutoff

namespace SquarePeg

theorem contact_fixed_point_general (T : ℝ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (ht : Continuous T)
    (hlip : ∀ x y, |T x-T y| ≤ c*|x-y|) :
    ∃ l, T l=l := by
  rcases lt_trichotomy (T 0) 0 with hn | hz | hp
  · let S : ℝ → ℝ := fun x => -T (-x)
    have hs : Continuous S := (ht.comp continuous_neg).neg
    have hsl : ∀ x y, |S x-S y| ≤ c*|x-y| := by
      intro x y
      have h := hlip (-x) (-y)
      dsimp [S]
      rw [show -T (-x)- -T (-y)= -(T (-x)-T (-y)) by ring, abs_neg]
      rw [show -x- -y= -(x-y) by ring, abs_neg] at h
      exact h
    obtain ⟨l,hl,_⟩ := contact_positive_fixed_point S c hc hc1
      (by simpa [S] using hn) hs hsl
    refine ⟨-l,?_⟩
    dsimp [S] at hl
    linarith
  · exact ⟨0,hz⟩
  · obtain ⟨l,hl,_⟩ := contact_positive_fixed_point T c hc hc1 hp ht hlip
    exact ⟨l,hl⟩

theorem global_contact_exists (f g : ℝ → ℝ) (e : ℝ)
    (he : 0 ≤ e) (he1 : e < 1)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hzero : f 0=g 0) (hgap : ∀ x, 0 < x → g x < f x) :
    ∃ L : ℝ → ℝ, Continuous L ∧ L 0=0 ∧
      (∀ x, 0 < x → 0 < L x) ∧
      (∀ x, contactOperator f g x (L x)=L x) := by
  have he2 : e*e < 1 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  have hfc : Continuous f := (show LipschitzWith ⟨e,he⟩ f from by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using hf x y).continuous
  have hgc : Continuous g := (show LipschitzWith ⟨e,he⟩ g from by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using hg x y).continuous
  have hex : ∀ a, ∃ l, contactOperator f g a l=l := by
    intro a
    apply contact_fixed_point_general _ (e*e) (mul_nonneg he he) he2
    · unfold contactOperator
      exact continuous_const.sub (hgc.comp
        ((continuous_const.add (hfc.comp (continuous_const.add continuous_id))).sub continuous_const))
    · intro x y
      exact contactOperator_bound f g a x y e e he hf hg
  choose L hL using hex
  refine ⟨L,contact_continuous f g L e he he1 hf hg hL,?_,?_,hL⟩
  · have hz : contactOperator f g 0 0=0 := by simp [contactOperator,hzero]
    have h := contactOperator_bound f g 0 (L 0) 0 e e he hf hg
    rw [hL 0,hz,sub_zero] at h
    have hh : (1-e*e)*|L 0| ≤ 0 := by
      linarith
    have hp : 0 < 1-e*e := sub_pos.mpr he2
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos hp (abs_pos.mpr hn))
  · intro x hx
    have hp : 0 < contactOperator f g x 0 := by
      unfold contactOperator
      simpa [add_sub_cancel_right] using sub_pos.mpr (hgap x hx)
    exact (contact_fixed_point_bounds _ (e*e) (L x)
      (mul_nonneg he he) he2 hp
      (fun u v => contactOperator_bound f g x u v e e he hf hg)
      (hL x)).1

end SquarePeg
