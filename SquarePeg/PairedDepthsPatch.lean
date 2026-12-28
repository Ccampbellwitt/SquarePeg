import SquarePeg.PairedDepthsRaySupport

/-! # Signs of the defining function near a graph tip -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence
open scoped ComplexConjugate

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O : ℂ} {d e : Circle} {f g : ℝ → ℝ}

theorem make_patch (s : Setting γ ρ O) (r : Ray γ O d e)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    {B : ℝ} (bp : 0 < B)
    (zero : ∀ u v : ℝ, |u| < B → |v| < B →
      (localPoint d (γ e) u v ∈ range γ ↔ 0 ≤ u ∧ (v = -f u ∨ v = g u))) :
    ∃ L, Patch γ ρ d (γ e) f g L := by
  have rp : 0 < ‖γ e-O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h => s.inside.ne' ((s.bd _).mpr ⟨e,h⟩)))
  let L := min B ‖γ e-O‖ / 32
  have lp : 0 < L := by unfold L; positivity
  have lb : 16*L < B := by unfold L; linarith [min_le_left B ‖γ e-O‖]
  have lr : 8*L < ‖γ e-O‖ := by unfold L; linarith [min_le_right B ‖γ e-O‖]
  have small : 8*L < B := by linarith
  refine ⟨L,lp,hf,hg,cf,cg,fun u v hu hv => zero u v (hu.trans small) (hv.trans small),?_⟩
  intro u v hu hv
  let W := fun x y => ρ (localPoint d (γ e) x y)
  have cr := s.sign
  have wzero : ∀ x y : ℝ, |x| < B → |y| < B →
      (W x y = 0 ↔ 0 ≤ x ∧ (y = -f x ∨ y = g x)) :=
    fun x y hx hy => (s.bd _).trans (zero x y hx hy)
  obtain ⟨ul,ur⟩ := abs_lt.mp hu
  obtain ⟨vl,vr⟩ := abs_lt.mp hv
  constructor
  · intro h
    have pu := strict_support s r h
    rw [depth_local] at pu
    have nz : ¬ (v = -f u ∨ v = g u) :=
      fun t => h.ne' ((wzero u v (hu.trans small) (hv.trans small)).mpr ⟨pu.le,t⟩)
    have escape : ∀ k : ℝ → ℝ, Continuous k → k u = v →
        (∀ x ∈ Icc 0 u, |k x| < B ∧ ¬ (k x = -f x ∨ k x = g x)) → False := by
      intro k ck ku avoid
      have c : Continuous (fun x => W x (k x)) := by unfold W localPoint coords; apply cr.comp; fun_prop
      have start : W 0 (k 0) ≤ 0 := by
        apply le_of_not_gt
        intro pos
        have p := strict_support s r pos
        rw [depth_local] at p
        exact lt_irrefl _ p
      have last : 0 < W u (k u) := by rw [ku]; exact h
      obtain ⟨x,hx,eq⟩ := intermediate_value_Icc pu.le c.continuousOn
        (show (0:ℝ) ∈ Icc (W 0 (k 0)) (W u (k u)) from ⟨start,last.le⟩)
      have xb : |x| < B := by rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt (ur.trans small)
      exact (avoid x hx).2 ((wzero x _ xb (avoid x hx).1).mp eq).2
    have bound : ∀ k, InCone k → ∀ x ∈ Icc 0 u, k x < 8*L := by
      intro k hk x hx
      rcases hx.1.eq_or_lt with eq | px
      · rw [hk.1 x eq.ge]; positivity
      exact (hk.2 x px).2.trans (hx.2.trans_lt ur)
    refine ⟨pu,?_,?_⟩
    · apply lt_of_not_ge
      intro le
      have lt := lt_of_le_of_ne le (fun eq => nz (Or.inl eq))
      apply escape (fun x => -f x + (v + f u)) (by fun_prop) (by simp)
      intro x hx
      have a := nonnegative_height hf x
      have b := nonnegative_height hg x
      have d := bound f hf x hx
      have i := (hf.2 u pu).1
      refine ⟨abs_lt.mpr ⟨by linarith only [a,b,d,i,lt,lb,vl,vr],by linarith only [a,b,d,i,lt,lb,vl,vr]⟩,?_⟩
      rintro (eq|eq) <;> linarith only [a,b,eq,lt]
    · apply lt_of_not_ge
      intro le
      have lt := lt_of_le_of_ne le (fun eq => nz (Or.inr eq.symm))
      apply escape (fun x => g x + (v - g u)) (by fun_prop) (by simp)
      intro x hx
      have a := nonnegative_height hf x
      have b := nonnegative_height hg x
      have d := bound g hg x hx
      have i := (hg.2 u pu).1
      refine ⟨abs_lt.mpr ⟨by linarith only [a,b,d,i,lt,lb,vl,vr],by linarith only [a,b,d,i,lt,lb,vl,vr]⟩,?_⟩
      rintro (eq|eq) <;> linarith only [a,b,eq,lt]
  · rintro ⟨pu,lo,hi⟩
    have axis : 0 < W u 0 := inner_axis s r pu (ur.trans lr)
    have c : Continuous (W u) := by unfold W localPoint coords; apply cr.comp; fun_prop
    apply lt_of_not_ge
    intro le
    have all : ∀ y ∈ Ioo (-f u) (g u), W u y ≠ 0 := by
      intro y hy eq
      have yb : |y| < B := abs_lt.mpr ⟨by linarith [hy.1,(hf.2 u pu).2],
        by linarith [hy.2,(hg.2 u pu).2]⟩
      exact ((wzero u y (hu.trans small) yb).mp eq).2.elim hy.1.ne' hy.2.ne
    obtain ⟨y,hy,eq⟩ := isPreconnected_Ioo.intermediate_value
      (show v ∈ Ioo (-f u) (g u) from ⟨lo,hi⟩) (show 0 ∈ Ioo (-f u) (g u) from
        ⟨neg_neg_of_pos (hf.2 u pu).1,(hg.2 u pu).1⟩)
      c.continuousOn (show (0:ℝ) ∈ Icc (W u v) (W u 0) from ⟨le,axis.le⟩)
    exact all y hy eq

end SquarePeg.ArcReturn.PairedDepths.Localization
end
