import SquarePeg.PairedDepthsEarlierLow

/-! A low point common to two shifted intervals. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g F G : ℝ → ℝ} {s t h u k D : ℝ}

private theorem low_derivative {J j : ℝ → ℝ} {b : ℝ}
    (e : ∀ z, HasDerivAt J (j z) z) (cj : Continuous j)
    (up : 0 < u) (high : b < j 0) (low : J u - J 0 ≤ b*u) :
    ∃ z ∈ Ioo 0 u, j z < b := by
  have cJ : Continuous J := continuous_iff_continuousAt.mpr fun y => (e y).continuousAt
  obtain ⟨δ,dp,d⟩ := Metric.continuousAt_iff.mp (cj.continuousAt (x := 0))
    (j 0-b) (by linarith)
  let v := min δ u / 2
  have vp : 0 < v := half_pos (lt_min dp up)
  have vd : v < δ := by unfold v; linarith [min_le_left δ u]
  have vu : v < u := by unfold v; linarith [min_le_right δ u]
  obtain ⟨a,ha,da⟩ := exists_hasDerivAt_eq_slope J j vp cJ.continuousOn
    (fun z _ => e z)
  have near : dist a 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos ha.1]
    exact ha.2.trans vd
  have hi := d near
  rw [Real.dist_eq,abs_lt] at hi
  have step : b*(v-0) < J v-J 0 := by
    rw [← lt_div_iff₀ (by linarith : 0 < v-0),← da]
    linarith [hi.1]
  obtain ⟨w,hw,dw⟩ := exists_hasDerivAt_eq_slope J j vu cJ.continuousOn
    (fun z _ => e z)
  exact ⟨w,⟨vp.trans hw.1,hw.2⟩, by
    rw [dw,div_lt_iff₀ (by linarith : 0 < u-v)]
    linarith only [low,step]⟩

def jointMass (F G : ℝ → ℝ) (s t z : ℝ) :=
  F s - F (s-z) + (G t - G (t-z))

theorem joint_derivative (e : ∀ z, HasDerivAt F (f z) z)
    (j : ∀ z, HasDerivAt G (g z) z) (s t z : ℝ) :
    HasDerivAt (jointMass F G s t) (f (s-z) + g (t-z)) z := by
  have idz := hasDerivAt_id' z
  have a := ((e (s-z)).comp z (idz.const_sub s)).const_sub (F s)
  have b := ((j (t-z)).comp z (idz.const_sub t)).const_sub (G t)
  convert a.add b using 1
  norm_num

theorem cost_bound (kc : k^2 + 2*k ≤ 1) (up : 0 < u)
    (uh : u ≤ h) (D : ℝ) :
    (u^2-D^2)/2 ≤ (h - k*(h+|D|))*u := by
  have ku : k ≤ 1 := by linarith [sq_nonneg k]
  have r := mul_nonneg (mul_nonneg up.le (sub_nonneg.mpr ku)) (sub_nonneg.mpr uh)
  have a := sq_nonneg (|D|-k*u)
  have b := mul_le_mul_of_nonneg_right kc (sq_nonneg u)
  linarith only [r,a,b,sq_abs D]

theorem shared_depression (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (kn : 0 ≤ k) (kc : k^2 + 2*k ≤ 1) (up : 0 < u) (uh : u ≤ h)
    (outer : h < f s + g t) (inner : f (s-h) + g (t-h) = h)
    (bad : jointMass F G s t u ≤ (u^2-(t-s)^2)/2) :
    ∃ z ∈ Ioo 0 u,
      k*(h+|t-s|) < (f (s-h)-f (s-z)) + (g (t-h)-g (t-z)) ∧
      k*(h+|t-s|) < (f s-f (s-z)) + (g t-g (t-z)) := by
  let b := h-k*(h+|t-s|)
  have cb : Continuous (fun z => f (s-z) + g (t-z)) := by fun_prop
  have hi : b < f (s-0) + g (t-0) := by
    unfold b
    simp only [sub_zero]
    linarith [mul_nonneg kn (show 0 ≤ h+|t-s| by linarith [abs_nonneg (t-s)])]
  have lo : jointMass F G s t u-jointMass F G s t 0 ≤ b*u := by
    rw [show jointMass F G s t 0 = 0 by simp [jointMass],sub_zero]
    exact bad.trans (cost_bound kc up uh (t-s))
  obtain ⟨z,hz,p⟩ := low_derivative (joint_derivative e j s t) cb up hi lo
  change f (s-z)+g (t-z) < h-k*(h+|t-s|) at p
  exact ⟨z,hz,by linarith only [p,inner],by linarith only [p,outer]⟩

end SquarePeg.ArcReturn.PairedDepths
