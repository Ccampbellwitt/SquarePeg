import SquarePeg.JumpContact

/-!
# A uniform angular estimate for short comparisons

Only the prediction in the closed exterior requires rounding.
The estimate uses its distance to a mark, with no lower bound on
the size of the chord.
-/
noncomputable section
namespace SquarePeg.SidePasting.Sectors
open Set Real Metric AlignedIncidence

variable {γ : ℝ → ℂ} {X Y Z : ℂ} {σ : ℝ} (a : Sectors γ)

theorem exterior_exp (h : Shot γ σ X Y Z) (hz : a.ρ Z ≤ 0) :
    Circle.exp (2*π*(σ*a.exterior σ X Y Z)) = a.k.α Y / a.k.α Z := by
  have eq : σ*a.exterior σ X Y Z = a.k.χ Z X - a.k.χ Y X - (-σ/8) := by
    unfold exterior
    rcases h.sign with e|e <;> rw [e] <;> ring
  have rev (U : ℂ) (hu : U ≠ X) : bearing (X-U) = Circle.exp π * bearing (U-X) := by
    apply Circle.ext
    rw [← neg_sub U X,flip (sub_ne_zero.mpr hu),Circle.coe_mul,Circle.coe_exp,
      Complex.exp_pi_mul_I,neg_one_mul]
  rw [eq,mul_sub,mul_sub,Circle.exp_sub,Circle.exp_sub,
    a.chart (a.outside _ hz) h.atX h.zx,a.chart (a.on_curve h.atY) h.atX h.xy.symm,
    div_div_div_comm,rev _ h.zx,rev _ h.xy.symm,mul_div_mul_left_eq_div,
    h.bearing_eq,div_right_comm,div_self',one_div,inv_div]

theorem angle_radius {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∀ r : ℝ, dist (Circle.exp (2*π*r)) 1 < ε →
      ∃ j : ℤ, |r-j| < δ := by
  have c : ContinuousAt (fun u : Circle => Complex.arg (u : ℂ)) 1 :=
    (Complex.continuousAt_arg (by simp :
      ((1 : Circle) : ℂ) ∈ Complex.slitPlane)).comp continuousAt_subtype_val
  obtain ⟨ε,he,h⟩ := Metric.continuousAt_iff.mp c (2*π*δ) (by positivity)
  refine ⟨ε,he,fun r hr => ?_⟩
  let z := Circle.exp (2*π*r)
  have a : |Complex.arg (z : ℂ)| < 2*π*δ := by
    simpa [z,Real.dist_eq] using h hr
  obtain ⟨j,hj⟩ := Circle.exp_eq_exp.mp
    (show Circle.exp (2*π*r) = Circle.exp (Complex.arg (z : ℂ)) from (Circle.exp_arg z).symm)
  refine ⟨j,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*π by positivity)
  rw [← abs_of_pos (show 0 < 2*π by positivity),← abs_mul]
  rw [show 2*π*(r-j) = Complex.arg (z : ℂ) by linarith,abs_of_pos (show 0 < 2*π by positivity)]
  exact a

theorem circle_dist (u v : Circle) : dist (u/v) 1 = dist u v := by
  change dist ((u : ℂ) / (v : ℂ)) 1 = dist (u : ℂ) (v : ℂ)
  rw [dist_eq_norm_sub,dist_eq_norm_sub,div_sub_one v.coe_ne_zero,norm_div,v.norm_coe,div_one]

theorem collar (c : IsCompact (range γ)) (ca : ContinuousOn a.k.α a.k.ext)
    {δ : ℝ} (d : 0 < δ) :
    ∃ r > 0, ∀ {σ X Y Z}, Shot γ σ X Y Z → a.ρ Z ≤ 0 → dist Y Z < r →
      ∃ j : ℤ, |a.exterior σ X Y Z-j| < δ := by
  let K := cthickening 1 (range γ) ∩ {x | a.ρ x ≤ 0}
  have ck : IsCompact K := c.cthickening.inter_right (isClosed_le a.cr continuous_const)
  have u : UniformContinuousOn a.k.α K :=
    ck.uniformContinuousOn_of_continuous (ca.mono (fun x hx => a.outside _ hx.2))
  obtain ⟨ε,he,harg⟩ := angle_radius d
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.mp u ε he
  refine ⟨min r 1,lt_min hr zero_lt_one,?_⟩
  intro σ X Y Z shot hz m
  have hy : Y ∈ K := ⟨self_subset_cthickening _ shot.atY,((a.boundary _).mpr shot.atY).le⟩
  have hz' : Z ∈ K :=
    ⟨mem_cthickening_of_dist_le _ _ _ _ shot.atY
      (by rw [dist_comm]; exact (lt_min_iff.mp m).2.le),hz⟩
  have eq : dist (Circle.exp (2*π*(σ*a.exterior σ X Y Z))) 1 < ε := by
    rw [a.exterior_exp shot hz]
    rw [circle_dist]
    exact h _ hy _ hz' (lt_min_iff.mp m).1
  obtain ⟨j,hj⟩ := harg _ eq
  rcases shot.sign with e|e
  · rw [e,one_mul] at hj
    exact ⟨j,by rwa [e]⟩
  refine ⟨-j,?_⟩
  rw [Int.cast_neg,← abs_neg,neg_sub]
  simpa only [e,neg_one_mul,sub_eq_add_neg,add_comm] using hj

end SquarePeg.SidePasting.Sectors
