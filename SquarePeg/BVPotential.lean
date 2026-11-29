import SquarePeg.PredecessorConvergence

namespace SquarePeg

theorem signed_contact_ratio_bound (x y m s t e : ℝ)
    (he : 0 ≤ e) (he1 : e < 1) (hy : 0 < y)
    (hm : |m| ≤ e) (hs : |s| ≤ e)
    (h : x*(1+m*s) ≤ y*(1+m*t)) :
    x ≤ y*(1+(e/(1-e^2))*|t-s|) := by
  have hd : 0 < 1-e^2 := by nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  have hms : |m*s| ≤ e^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hm hs (abs_nonneg _) he
  have hden : 1-e^2 ≤ 1+m*s := by linarith [(abs_le.mp hms).1]
  have hnum : m*(t-s) ≤ e*|t-s| := calc
    _ ≤ |m*(t-s)| := le_abs_self _
    _ = |m| * |t-s| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  by_cases hxy : x ≤ y
  · have hh : 0 ≤ (e/(1-e^2))*|t-s| := by positivity
    nlinarith [mul_nonneg (le_of_lt hy) hh]
  · have hx : 0 ≤ x-y := by linarith
    have h1 := mul_le_mul_of_nonneg_left hden hx
    have h2 := mul_le_mul_of_nonneg_left hnum (le_of_lt hy)
    have h3 : (x-y)*(1-e^2) ≤ y*(e*|t-s|) := by nlinarith only [h,h1,h2]
    have h4 : x-y ≤ y*(e*|t-s|)/(1-e^2) := (le_div_iff₀ hd).2 h3
    have heq : y*(e*|t-s|)/(1-e^2) = y*((e/(1-e^2))*|t-s|) := by ring
    rw [heq] at h4
    linarith

theorem bv_potential_noncollapse (w u v : ℕ → ℝ) (C A B : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n, 0 < w n)
    (hu : ∀ n, u (n+1) ≤ u n) (hv : ∀ n, v (n+1) ≤ v n)
    (hA : ∀ n, A ≤ u n) (hB : ∀ n, B ≤ v n)
    (hstep : ∀ n, w n ≤ w (n+1)*(1+C*|(u (n+1)-v (n+1))-(u n-v n)|))
    (hlim : Filter.Tendsto w Filter.atTop (nhds 0)) : False := by
  apply log_budget_noncollapse w (C*(u 0+v 0-A-B)) hw hlim
  have hlocal : ∀ n, Real.log (w n)-Real.log (w (n+1)) ≤
      C*(u n+v n-u (n+1)-v (n+1)) := by
    intro n
    have ha : |(u (n+1)-v (n+1))-(u n-v n)| ≤
        u n+v n-u (n+1)-v (n+1) := by
      apply abs_le.mpr
      constructor <;> linarith [hu n,hv n]
    have hb := mul_le_mul_of_nonneg_left ha hC
    have hc := Real.add_one_le_exp (C*(u n+v n-u (n+1)-v (n+1)))
    have hd : w n ≤ w (n+1)*Real.exp (C*(u n+v n-u (n+1)-v (n+1))) :=
      (hstep n).trans (mul_le_mul_of_nonneg_left (by linarith only [hb,hc]) (le_of_lt (hw _)))
    have he := Real.strictMonoOn_log.monotoneOn (hw n)
      (mul_pos (hw _) (Real.exp_pos _)) hd
    rw [Real.log_mul (ne_of_gt (hw _)) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at he
    linarith
  have htel : ∀ n, Real.log (w 0)-Real.log (w n) ≤ C*(u 0+v 0-u n-v n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => nlinarith only [ih,hlocal n]
  intro n
  have hbound := mul_le_mul_of_nonneg_left (show u 0+v 0-u n-v n ≤ u 0+v 0-A-B by linarith [hA n,hB n]) hC
  exact (htel n).trans hbound

end SquarePeg
