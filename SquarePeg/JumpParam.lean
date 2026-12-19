import SquarePeg.JumpDisk

/-!
# Parameter calibration on the ordered strip

The phase on the boundary is the circle parameter. This fixes the
gap in (0,1), supplies the compactness and small-chord estimates, and
makes a half turn between two actual marks uniformly macroscopic.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Real AlignedIncidence

variable {γ : ℝ → ℂ} {a : Sectors γ} {u v : ℝ}

structure Calibrated (a : Sectors γ) : Prop where
  cont : Continuous γ
  param : ∀ t, a.k.α (γ t) = Circle.exp (2*π*t)

namespace Calibrated

private theorem turns {x y : ℝ} (h : Circle.exp (2*π*x) = Circle.exp (2*π*y)) :
    ∃ j : ℤ, x-y = j := by
  obtain ⟨j,he⟩ := Circle.exp_eq_exp.mp h
  refine ⟨j,?_⟩
  apply mul_left_cancel₀ (by positivity : 2*π ≠ 0)
  linarith

variable (h : Calibrated a)
include h

theorem periodic : Function.Periodic γ 1 := by
  intro x
  apply a.alpha (mem_range_self _) (mem_range_self _)
  rw [h.param,h.param,mul_add,mul_one,Circle.exp_add,Circle.exp_two_pi,mul_one]

theorem int_period (j : ℤ) (x : ℝ) : γ (x-j) = γ x := by
  simpa using (h.periodic.sub_zsmul_eq (x := x) j)

theorem compact : IsCompact (range γ) := by
  have e : range γ = γ '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨x,rfl⟩
    exact ⟨Int.fract x,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,h.int_period ⌊x⌋ x⟩
  rw [e]
  exact isCompact_Icc.image h.cont

theorem small {r : ℝ} (hr : 0 < r) :
    ∃ b > 0, ∀ p ∈ band b, dist (γ p.1) (γ p.2) < r := by
  have un := (isCompact_Icc (a := (0:ℝ)) (b := 2)).uniformContinuousOn_of_continuous
    h.cont.continuousOn
  obtain ⟨b,hb,un'⟩ := Metric.uniformContinuousOn_iff.mp un _ hr
  refine ⟨min b 1,lt_min hb zero_lt_one,?_⟩
  rintro ⟨u,v⟩ ⟨p,s⟩
  change 0 < v-u at p
  obtain ⟨q,w⟩ := lt_min_iff.mp (show v-u < min b 1 from s)
  have l : 0 ≤ u-(⌊u⌋:ℝ) := Int.fract_nonneg _
  have k : u-(⌊u⌋:ℝ) < 1 := Int.fract_lt_one _
  change dist (γ u) (γ v) < r
  rw [← h.int_period ⌊u⌋ u,← h.int_period ⌊u⌋ v]
  apply un' _ ⟨l,by linarith⟩ _ ⟨by linarith,by linarith⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem ne (l : 0 < v-u) (r : v-u < 1) : γ u ≠ γ v := by
  intro e
  have k := congrArg a.k.α e.symm
  rw [h.param,h.param] at k
  obtain ⟨j,eq⟩ := turns k
  rw [eq] at l r
  have l' : 0 < j := by exact_mod_cast l
  have r' : j < 1 := by exact_mod_cast r
  omega

theorem forward (l : 0 < v-u) (r : v-u < 1) : gap a.k (γ u) (γ v) = v-u := by
  have e := a.gap_exp (mem_range_self u) (mem_range_self v) (h.ne l r)
  rw [h.param,h.param,← Circle.exp_sub,← mul_sub] at e
  obtain ⟨j,eq⟩ := turns e
  obtain ⟨p,q⟩ := a.positive _ (mem_range_self u) _ (mem_range_self v) (h.ne l r)
  have l' : (-1:ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have r' : j < 1 := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  rw [show j = 0 by omega,Int.cast_zero] at eq
  linarith

theorem reverse (l : 0 < v-u) (r : v-u < 1) : gap a.k (γ v) (γ u) = 1-(v-u) := by
  rw [← h.forward l r]
  unfold gap
  ring

theorem alpha_cont : ContinuousOn a.k.α a.k.ext := by
  apply continuousOn_of_locally_continuousOn
  intro x _
  have remote : ∃ t, x ≠ γ t := by
    by_cases e : x = γ 0
    · exact ⟨1/2,e.symm ▸ h.ne (by norm_num) (by norm_num)⟩
    exact ⟨0,e⟩
  obtain ⟨t,ne⟩ := remote
  let R := a.k.ext ∩ {z | z ≠ γ t}
  refine ⟨{z | z ≠ γ t},isOpen_ne_fun continuous_id continuous_const,ne,?_⟩
  have b : ContinuousOn (fun z => bearing (γ t-z)) R :=
    continuousOn_iff_continuous_restrict.mpr (continuous_bearing
      (f := fun z : R => γ t-z.val) (continuous_const.sub continuous_subtype_val)
      (fun z => sub_ne_zero.mpr (Ne.symm z.property.2)))
  have k : ContinuousOn (fun z => a.k.χ z (γ t)) R :=
    a.k.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hz.1,mem_range_self _,hz.2⟩)
  have hc : ContinuousOn (fun z => Circle.exp (2*π*a.k.χ z (γ t))) R :=
    Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul k)
  refine (b.div' hc).congr ?_
  intro z hz
  dsimp only
  rw [a.k.lift _ hz.1 _ hz.2,div_div_cancel]

/-- The half-gap floor depends on the fixed parametrized curve
and works for all the predictions and all short comparisons. -/
theorem half_floor :
    ∃ r > 0, ∀ {σ X Y Z}, Shot γ σ X Y Z → Z ∈ range γ →
      a.separation σ X Y Z = 1/2 → r ≤ dist Y Z := by
  have c := h.compact.uniformContinuousOn_of_continuous (h.alpha_cont.mono
    (show range γ ⊆ a.k.ext from fun _ hx => a.on_curve hx))
  have d := dist_pos.mpr Circle.exp_pi_ne_one
  obtain ⟨r,hr,hc⟩ := Metric.uniformContinuousOn_iff.mp c _ d
  refine ⟨r,hr,?_⟩
  intro σ X Y Z shot hz e
  have ratio : a.k.α Y / a.k.α Z = Circle.exp π := by
    have m : Circle.exp (2*π*(gap a.k X Y - gap a.k X Z)) = a.k.α Y / a.k.α Z := by
      rw [mul_sub,Circle.exp_sub,a.gap_exp shot.atX shot.atY shot.xy,
        a.gap_exp shot.atX hz shot.zx.symm,div_div_div_cancel_right]
    rw [← m]
    unfold Sectors.separation at e
    rcases shot.sign with s|s
    · rw [s,one_mul] at e
      rw [e,show 2*π*(1/2) = π by ring]
    rw [s,neg_one_mul] at e
    apply Circle.exp_eq_exp.mpr
    exact ⟨-1,by push_cast; linear_combination -2*π*e⟩
  apply le_of_not_gt
  intro sm
  have he := hc _ shot.atY _ hz sm
  rw [← ratio] at he
  rw [Sectors.circle_dist] at he
  exact (lt_irrefl _ he)

end Calibrated
end SquarePeg.SidePasting
