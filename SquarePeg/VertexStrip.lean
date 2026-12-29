import SquarePeg.RightAngleSupport

/-!
# Depth bound at the vertex of a truncated cone

Every strict interior point lies between two genuine boundary points on
its vertical line. The lower support and the two sloping supports then
bound the depth of a partner of the vertex in either base role.
-/

noncomputable section
namespace SquarePeg.Quadrant
open Set Support

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {a : Circle} {h L : ℝ}

private theorem vertical_perturb (d : Defining γ ρ) {z : ℂ} (hz : 0 < ρ z) :
    ∃ x y : ℂ, 0 ≤ ρ x ∧ x.re = z.re ∧ x.im < z.im ∧
      0 ≤ ρ y ∧ y.re = z.re ∧ z.im < y.im := by
  let f := fun t : ℝ => z + (t : ℂ) * Complex.I
  have cf : Continuous (fun t => ρ (f t)) := d.cont.comp (by unfold f; fun_prop)
  obtain ⟨ε,ep,sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const cf) 0
    (show 0 < ρ (f 0) by simpa [f] using hz)
  have pos (t : ℝ) (ht : |t| < ε) : 0 ≤ ρ (f t) :=
    le_of_lt (show 0 < ρ (f t) from sub (by simpa [Metric.mem_ball,Real.dist_eq] using ht))
  refine ⟨f (-(ε/2)),f (ε/2),pos _ ?_,?_,?_,pos _ ?_,?_,?_⟩
  · rw [abs_neg,abs_of_pos (half_pos ep)]
    exact half_lt_self ep
  · simp [f]
  · simp [f,ep]
  · rw [abs_of_pos (half_pos ep)]
    exact half_lt_self ep
  · simp [f]
  · simp [f,ep]

/-- A vertical line through a strict interior point meets the original
curve strictly below and strictly above that point. -/
theorem vertical_contacts (d : Defining γ ρ) {z : ℂ} (hz : 0 < ρ z) :
    ∃ b c : Circle, (γ b).re = z.re ∧ (γ b).im < z.im ∧
      (γ c).re = z.re ∧ z.im < (γ c).im := by
  let K := {w : ℂ | 0 ≤ ρ w} ∩ {w | w.re = z.re}
  have ck : IsCompact K := d.region.inter_right
    (isClosed_eq Complex.continuous_re continuous_const)
  have mem : z ∈ K := ⟨hz.le,rfl⟩
  obtain ⟨x,hx,lo⟩ := ck.exists_isMinOn ⟨z,mem⟩ Complex.continuous_im.continuousOn
  obtain ⟨y,hy,hi⟩ := ck.exists_isMaxOn ⟨z,mem⟩ Complex.continuous_im.continuousOn
  have zx : ρ x = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) hx.1
    obtain ⟨w,_,hw,e,lt,_⟩ := vertical_perturb d h
    exact not_le.mpr lt (lo (show w ∈ K from ⟨hw,e.trans hx.2⟩))
  have zy : ρ y = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) hy.1
    obtain ⟨_,w,_,_,_,hw,e,lt⟩ := vertical_perturb d h
    exact not_le.mpr lt (hi (show w ∈ K from ⟨hw,e.trans hy.2⟩))
  obtain ⟨b,rfl⟩ := (d.zero _).mp zx
  obtain ⟨c,rfl⟩ := (d.zero _).mp zy
  obtain ⟨w,v,hw,ew,lw,hv,ev,lv⟩ := vertical_perturb d hz
  exact ⟨b,c,hx.2,(lo (show w ∈ K from ⟨hw,ew⟩)).trans_lt lw,
    hy.2,lv.trans_le (hi (show v ∈ K from ⟨hv,ev⟩))⟩

theorem strict_strip (d : Defining γ ρ) (lp : 0 < L)
    (strip : ∀ b : Circle, -h ≤ (γ b).im ∧ h * |(γ b).re| ≤ L * (-(γ b).im))
    {z : ℂ} (hz : 0 < ρ z) :
    -h < z.im ∧ h * |z.re| < L * (-z.im) := by
  obtain ⟨b,c,_,lo,ex,hi⟩ := vertical_contacts d hz
  refine ⟨(strip b).1.trans_lt lo,?_⟩
  rw [← ex]
  exact (strip c).2.trans_lt (mul_lt_mul_of_pos_left (neg_lt_neg hi) lp)

/-- At a vertex contact, the depth t of the other base point satisfies
t(h+L) < hL. No choice of ordering of the two base points is needed. -/
theorem vertex_strip (d : Defining γ ρ) (origin : γ a = 0) (hp : 0 < h) (lp : 0 < L)
    (strip : ∀ b : Circle, -h ≤ (γ b).im ∧ h * |(γ b).re| ≤ L * (-(γ b).im))
    {p : Pair} (insidePair : p ∈ inside γ ρ) (hit : p.1 = a ∨ p.2 = a) :
    (-(γ p.1).im - (γ p.2).im) * (h + L) < h * L := by
  obtain ⟨left,right⟩ := inside_readings insidePair
  obtain ⟨loP,sideP⟩ := strict_strip d lp strip left
  obtain ⟨loQ,sideQ⟩ := strict_strip d lp strip right
  rcases hit with e|e
  · have slope := (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans_lt sideP
    have bottom := mul_lt_mul_of_pos_left loQ lp
    simp [first,second,e,origin,Complex.mul_re,Complex.mul_im] at slope bottom ⊢
    linarith only [slope,bottom]
  · have slope := (mul_le_mul_of_nonneg_left (neg_le_abs _) hp.le).trans_lt sideQ
    have bottom := mul_lt_mul_of_pos_left loP lp
    simp [first,second,e,origin,Complex.mul_re,Complex.mul_im] at slope bottom ⊢
    linarith only [slope,bottom]

end SquarePeg.Quadrant
