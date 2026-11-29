import SquarePeg.DefectBridge

namespace SquarePeg

noncomputable noncomputable def secantSlope (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f b-f a)/(b-a)

theorem secant_sub (F G : ℝ → ℝ) (a b : ℝ) :
    secantSlope (fun x => F x-G x) a b =
      secantSlope F a b-secantSlope G a b := by
  unfold secantSlope
  rw [← sub_div]
  congr 1
  ring

theorem secant_lower (F : ℝ → ℝ) (a b K : ℝ)
    (hab : a < b)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|) :
    -K ≤ secantSlope F a b := by
  unfold secantSlope
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  have h := hF b a
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  linarith only [(abs_le.mp h).1]

theorem ordered_secant_noncollapse (F G : ℝ → ℝ)
    (a w : ℕ → ℝ) (C K J : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n, 0 < w n)
    (ha : ∀ n, a (n+1) < a n)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|)
    (hG : ∀ x y, |G x-G y| ≤ J*|x-y|)
    (hmonoF : ∀ x y z, x < y → y < z →
      secantSlope F x y ≤ secantSlope F y z)
    (hmonoG : ∀ x y z, x < y → y < z →
      secantSlope G x y ≤ secantSlope G y z)
    (hstep : ∀ n, w n ≤ w (n+1)*(1+C*
      |secantSlope (fun x => F x-G x) (a (n+2)) (a (n+1)) -
       secantSlope (fun x => F x-G x) (a (n+1)) (a n)|))
    (hlim : Filter.Tendsto w Filter.atTop (nhds 0)) : False := by
  apply bv_potential_noncollapse w
    (fun n => secantSlope F (a (n+1)) (a n))
    (fun n => secantSlope G (a (n+1)) (a n))
    C (-K) (-J) hC hw
  · intro n
    exact hmonoF _ _ _ (ha (n+1)) (ha n)
  · intro n
    exact hmonoG _ _ _ (ha (n+1)) (ha n)
  · intro n
    exact secant_lower F _ _ K (ha n) hF
  · intro n
    exact secant_lower G _ _ J (ha n) hG
  · intro n
    have h := hstep n
    rw [secant_sub, secant_sub] at h
    exact h
  · exact hlim

end SquarePeg
