import SquarePeg.ProbeSeed

/-! Recognition of a finite logarithmic arm. A bound on radial
backtracking in the chart gives a strictly increasing parameter.
The arc inside the cutoff circle can use any parametrization. -/
noncomputable section
namespace SquarePeg.FiniteArm
open Set

abbrev unit := Icc (0:ℝ) 1

/-- The largest radius reached up to a given time. -/
def record (f : ℝ → ℝ) (t : ℝ) := sSup (f '' Icc 0 t)

variable {f : ℝ → ℝ} {a b t δ ε : ℝ}

theorem record_cont (hf : Continuous f) : ContinuousOn (record f) unit := by
  let g : ℝ → ℝ → ℝ := fun x y => f (min x y)
  have cg : Continuous (Function.uncurry g) := hf.comp (continuous_fst.min continuous_snd)
  have c := (isCompact_Icc (a := (0:ℝ)) (b := 1)).continuous_sSup (f := g) cg
  apply c.continuousOn.congr
  intro t ht
  change sSup (f '' Icc 0 t) = sSup (g t '' unit)
  congr 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx.1,hx.2.trans ht.2⟩,by simp [g,min_eq_right hx.2]⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,⟨le_min ht.1 hx.1,min_le_left _ _⟩,rfl⟩

theorem record_mono (hf : Continuous f) : MonotoneOn (record f) unit := by
  intro x hx y _ xy
  apply csSup_le ((nonempty_Icc.mpr hx.1).image f)
  intro z hz
  exact le_csSup (isCompact_Icc.image hf).bddAbove
    (image_mono (Icc_subset_Icc le_rfl xy) hz)

/-- All radii are between the two fixed cut radii. At every time
the radius lies within δ of every larger radius already encountered. -/
structure Outward (f : ℝ → ℝ) (δ : ℝ) : Prop where
  small : δ ∈ Ioo (0:ℝ) 1
  cont : Continuous f
  first : f 0 = δ
  last : f 1 = 1
  bounds : MapsTo f unit (Icc δ 1)
  folds : ∀ x ∈ unit, ∀ y ∈ unit, x ≤ y → f x ≤ f y + δ

theorem record_bounds (o : Outward f δ) (ht : t ∈ unit) :
    f t ≤ record f t ∧ record f t ≤ 1 ∧ record f t ≤ f t + δ := by
  have ne := (nonempty_Icc.mpr ht.1).image f
  refine ⟨le_csSup (isCompact_Icc.image o.cont).bddAbove
    ⟨t,right_mem_Icc.mpr ht.1,rfl⟩,csSup_le ne ?_,csSup_le ne ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (o.bounds (show x ∈ unit from ⟨hx.1,hx.2.trans ht.2⟩)).2
  rintro _ ⟨x,hx,rfl⟩
  exact o.folds x ⟨hx.1,hx.2.trans ht.2⟩ t ht hx.2

def radius (f : ℝ → ℝ) (δ t : ℝ) :=
  (1-δ)*record f t + δ*(δ+(1-δ)*t)

theorem radius_cont (o : Outward f δ) : ContinuousOn (radius f δ) unit := by
  unfold radius
  have recC := record_cont o.cont
  fun_prop

theorem radius_strict (o : Outward f δ) : StrictMonoOn (radius f δ) unit := by
  intro x hx y hy xy
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (record_mono o.cont hx hy xy.le) (sub_nonneg.mpr o.small.2.le))
    (mul_lt_mul_of_pos_left (by
      exact add_lt_add_left (mul_lt_mul_of_pos_left xy (sub_pos.mpr o.small.2)) _) o.small.1)

theorem radius_ends (o : Outward f δ) : radius f δ 0 = δ ∧ radius f δ 1 = 1 := by
  have h := record_bounds o (right_mem_Icc.mpr zero_le_one)
  have r1 : record f 1 = 1 := le_antisymm h.2.1 (o.last.symm.le.trans h.1)
  constructor
  · simp [radius,record,o.first]
    ring
  unfold radius
  rw [r1]
  ring

theorem radius_image (o : Outward f δ) : radius f δ '' unit = Icc δ 1 := by
  have ends := radius_ends o
  have m := (radius_strict o).monotoneOn
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨ends.1.symm.le.trans (m (left_mem_Icc.mpr zero_le_one) hx hx.1),
      (m hx (right_mem_Icc.mpr zero_le_one) hx.2).trans ends.2.le⟩
  simpa only [ends.1,ends.2] using intermediate_value_Icc zero_le_one (radius_cont o)

theorem radius_error (o : Outward f δ) (ht : t ∈ unit) :
    dist (f t) (radius f δ t) ≤ 2*δ := by
  obtain ⟨lo,hi,near⟩ := record_bounds o ht
  have small := o.small.1
  have pos := (o.bounds ht).1
  have tr := mul_nonneg (sub_nonneg.mpr o.small.2.le) ht.1
  have tu := mul_le_of_le_one_right (sub_nonneg.mpr o.small.2.le) ht.2
  have L : 0 ≤ δ + (1-δ)*t := by linarith
  have U : δ + (1-δ)*t ≤ 1 := by linarith
  rw [Real.dist_eq,abs_le]
  unfold radius
  constructor
  · nlinarith [mul_le_of_le_one_right small.le U]
  nlinarith [mul_nonneg small.le L, mul_le_of_le_one_right small.le hi]

/-- The bound only uses uniform continuity of the model. -/
theorem straighten {g : ℝ → ℂ} (cg : ContinuousOn g unit) (pe : 0 < ε) :
    ∃ d > 0, ∀ {δ : ℝ} {f : ℝ → ℝ}, δ < d → Outward f δ →
      ∀ z : ℝ → ℂ, (∀ t ∈ unit, dist (z t) (g (f t)) ≤ δ) →
      ∀ t ∈ unit, dist (z t) (g (radius f δ t)) < ε := by
  have u := isCompact_Icc.uniformContinuousOn_of_continuous cg
  obtain ⟨r,hr,ctrl⟩ := Metric.uniformContinuousOn_iff.mp u (ε/2) (by positivity)
  refine ⟨min (r/2) (ε/2),by positivity,?_⟩
  intro δ f sm o z err t ht
  have f1 : f t ∈ unit := ⟨o.small.1.le.trans (o.bounds ht).1,(o.bounds ht).2⟩
  have rt : radius f δ t ∈ Icc δ 1 := radius_image o ▸ mem_image_of_mem (radius f δ) ht
  have r1 : radius f δ t ∈ unit := ⟨o.small.1.le.trans rt.1,rt.2⟩
  have eq := ctrl _ f1 _ r1 ((radius_error o ht).trans_lt (by linarith [(lt_min_iff.mp sm).1]))
  exact (dist_triangle _ (g (f t)) _).trans_lt
    (by linarith [err t ht,(lt_min_iff.mp sm).2])

def direction (phase k r : ℝ) : ℂ :=
  Complex.exp ((phase-k*Real.log r : ℝ) * Complex.I)

def arm (phase k r : ℝ) : ℂ := (r : ℂ) * direction phase k r

variable {phase k : ℝ}

theorem arm_norm (phase k r : ℝ) : ‖arm phase k r‖ = |r| := by
  rw [arm,direction,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
    Real.norm_eq_abs,mul_one]

theorem arm_cont (phase k : ℝ) : Continuous (arm phase k) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases h : r = 0
  · subst r
    rw [ContinuousAt,show arm phase k 0 = 0 by simp [arm]]
    apply squeeze_zero_norm (fun x => (arm_norm phase k x).le)
    simpa using (show ContinuousAt (fun x : ℝ => |x|) 0 by fun_prop).tendsto
  have lr := Real.continuousAt_log h
  unfold arm direction
  fun_prop

/-- The smaller core can have arbitrary shape. -/
theorem core (z : ℂ) (hz : ‖z‖ ≤ δ) (ht : |t| ≤ δ) :
    dist z (arm phase k |t|) ≤ 2*δ := by
  rw [dist_eq_norm]
  apply (norm_sub_le _ _).trans
  rw [arm_norm,abs_abs]
  linarith

/-- Direction error is chordal distance on the unit circle. -/
theorem recognize (phase k : ℝ) (pe : 0 < ε) :
    ∃ d > 0, ∀ {δ : ℝ} (z : ℝ → ℂ), δ < d → Outward (fun t => ‖z t‖) δ →
      (∀ t ∈ unit, dist (z t / (‖z t‖ : ℂ)) (direction phase k ‖z t‖) ≤ δ) →
      ∃ u : ℝ → ℝ, ContinuousOn u unit ∧ StrictMonoOn u unit ∧ u '' unit = Icc δ 1 ∧
        u 0 = δ ∧ u 1 = 1 ∧ ∀ t ∈ unit, dist (z t) (arm phase k (u t)) < ε := by
  obtain ⟨d,pd,close⟩ := straighten (arm_cont phase k).continuousOn pe
  refine ⟨d,pd,?_⟩
  intro δ z sm o dir
  refine ⟨_,radius_cont o,radius_strict o,radius_image o,(radius_ends o).1,
    (radius_ends o).2,close sm o z ?_⟩
  intro t ht
  have lo : 0 < ‖z t‖ := o.small.1.trans_le (o.bounds ht).1
  have nz : (‖z t‖ : ℂ) ≠ 0 := by exact_mod_cast lo.ne'
  have eq : z t - arm phase k ‖z t‖ =
      (‖z t‖ : ℂ) * (z t / (‖z t‖ : ℂ) - direction phase k ‖z t‖) := by
    rw [mul_sub,mul_div_cancel₀ _ nz,arm]
  change dist (z t) (arm phase k ‖z t‖) ≤ δ
  rw [dist_eq_norm,eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lo,←dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (o.bounds ht).2).trans (dir t ht)

end SquarePeg.FiniteArm
end
