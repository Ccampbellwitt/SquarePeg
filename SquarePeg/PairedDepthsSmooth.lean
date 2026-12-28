import SquarePeg.PairedDepthsCut

/-!
# A smooth maximum and the small-retreat exclusion

The geometric input still required is the production of a failed
shortening at a top tangential zero. This file controls its distance
to the prescribed cutoff and rules out loss of positive size.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Real Set

def smoothOffset (D ε : ℝ) := (√(D^2+ε^2) - D - ε)/2
def smoothWeight (D ε : ℝ) := (1-D/√(D^2+ε^2))/2

structure SmoothTop (f g F G : ℝ → ℝ) (T ε s t h u : ℝ) : Prop where
  top : t = T - smoothOffset (t-s) ε
  short : 0 < u
  bound : u ≤ h
  outer : h < f s+g t
  inner : f (s-h)+g (t-h) = h
  tangent : tangentGap f g s t h (smoothWeight (t-s) ε) = 0
  integral : jointMass F G s t u ≤ (u^2-(t-s)^2)/2

variable {f g F G : ℝ → ℝ} {D T ε s t h u : ℝ}

theorem smooth_radius (D : ℝ) (ep : 0 < ε) :
    0 < √(D^2+ε^2) ∧ |D| ≤ √(D^2+ε^2) ∧ √(D^2+ε^2) ≤ |D|+ε := by
  have p : 0 < D^2+ε^2 := by positivity
  have e := Real.sq_sqrt p.le
  have r := Real.sqrt_pos.mpr p
  have n := abs_nonneg D
  refine ⟨r,?_,?_⟩
  · apply le_of_sq_le_sq _ r.le
    rw [e,sq_abs]
    linarith [sq_nonneg ε]
  apply le_of_sq_le_sq _ (add_nonneg n ep.le)
  rw [e]
  nlinarith [sq_abs D,mul_nonneg n ep.le]

theorem smooth_cut (ep : 0 < ε) (top : t = T - smoothOffset (t-s) ε) :
    T ≤ max s t ∧ max s t ≤ T+ε/2 := by
  obtain ⟨_,a,b⟩ := smooth_radius (t-s) ep
  unfold smoothOffset at top
  have id : 2 * max s t = t+s+|t-s| := by
    rcases le_total s t with e|e
    · rw [max_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
      ring
    rw [max_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]
    ring
  constructor <;> linarith only [top,id,a,b]

theorem weight_control (D : ℝ) (ep : 0 < ε) :
    smoothWeight D ε ∈ Icc 0 1 ∧
    D * smoothWeight D ε ≤ ε ∧ (-D) * (1-smoothWeight D ε) ≤ ε := by
  let R := √(D^2+ε^2)
  obtain ⟨rp,lo,hi⟩ := smooth_radius D ep
  have r : 0 < R := rp
  have d : -R ≤ D ∧ D ≤ R := abs_le.mp lo
  have u := (div_le_iff₀ r).mpr (show D ≤ 1*R by linarith [d.2])
  have l := (le_div_iff₀ r).mpr (show -1*R ≤ D by linarith [d.1])
  change (1-D/R)/2 ∈ Icc 0 1 ∧
    D*((1-D/R)/2) ≤ ε ∧ (-D)*(1-(1-D/R)/2) ≤ ε
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
  · rcases le_total D 0 with e|e
    · exact (mul_nonpos_of_nonpos_of_nonneg e (by linarith)).trans ep.le
    rw [abs_of_nonneg e] at hi
    have a : R - D ≤ ε := by unfold R; linarith only [hi]
    have j : D * (R-D) ≤ R * ε :=
      (mul_le_mul_of_nonneg_left a e).trans (mul_le_mul_of_nonneg_right d.2 ep.le)
    field_simp
    rw [div_le_iff₀ (show 0 < R*2 by positivity)]
    nlinarith only [j,mul_pos r ep]
  rcases le_total 0 D with e|e
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr e) (by linarith)).trans ep.le
  rw [abs_of_nonpos e] at hi
  have a : R + D ≤ ε := by unfold R; linarith only [hi]
  have j : -D * (R+D) ≤ R * ε :=
    (mul_le_mul_of_nonneg_left a (neg_nonneg.mpr e)).trans
      (mul_le_mul_of_nonneg_right (by linarith [d.1]) ep.le)
  field_simp
  rw [div_le_iff₀ (show 0 < R*2 by positivity)]
  nlinarith only [j,mul_pos r ep]

theorem height_lower (hf : InCone f) (cf : Continuous f) (tp : 0 < T)
    {U : ℝ} (tu : T ≤ U) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc (T/2) U, m ≤ f x := by
  obtain ⟨x,hx,lo⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show T/2 ≤ U by linarith)) cf.continuousOn
  exact ⟨f x,(hf.2 x ((half_pos tp).trans_le hx.1)).1,fun _ h => lo h⟩

/-- The failed retreat u has a lower bound independent of the
smoothing parameter, at the fixed positive cutoff T. -/
theorem short_floor (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z) (tp : 0 < T)
    {U : ℝ} (tu : T ≤ U) :
    ∃ m : ℝ, 0 < m ∧ ∀ s t u, max s t ∈ Icc T U → 0 < u →
      jointMass F G s t u ≤ (u^2-(t-s)^2)/2 → m ≤ u := by
  obtain ⟨a,ap,fa⟩ := height_lower hf cf tp tu
  obtain ⟨b,bp,gb⟩ := height_lower hg cg tp tu
  let m := min (T/2) (min a b)
  have mp : 0 < m := lt_min (half_pos tp) (lt_min ap bp)
  refine ⟨m,mp,?_⟩
  intro s t u mx up mass
  by_contra! small
  have der := joint_derivative e j s t
  have cont : Continuous (jointMass F G s t) :=
    continuous_iff_continuousAt.mpr fun z => (der z).continuousAt
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope (jointMass F G s t)
    (fun w => f (s-w)+g (t-w)) up cont.continuousOn (fun z _ => der z)
  have vt := hv.2.trans (small.trans_le (min_le_left _ _))
  have low : u ≤ f (s-v)+g (t-v) := by
    rcases le_total s t with m₁|m₁
    · rw [max_eq_right m₁] at mx
      have q := gb (t-v) ⟨by linarith [mx.1], by linarith [mx.2,hv.1]⟩
      exact ((small.le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (q.trans (le_add_of_nonneg_left (nonnegative_height hf _)))
    rw [max_eq_left m₁] at mx
    have q := fa (s-v) ⟨by linarith [mx.1], by linarith [mx.2,hv.1]⟩
    exact ((small.le.trans (min_le_right _ _)).trans (min_le_left _ _)).trans
      (q.trans (le_add_of_nonneg_right (nonnegative_height hg _)))
  rw [dv,show jointMass F G s t 0 = 0 by simp [jointMass],sub_zero,sub_zero,
    le_div_iff₀ up] at low
  linarith only [mass,low,sq_pos_of_pos up,sq_nonneg (t-s)]

end SquarePeg.ArcReturn.PairedDepths
end
