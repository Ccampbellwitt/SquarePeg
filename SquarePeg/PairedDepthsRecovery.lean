import SquarePeg.PairedDepthsTravel

/-! Controlling rises uses the whole short interval and gives a larger constant. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g F G V : ℝ → ℝ} {S T k u s t h : ℝ}

theorem forced_rise_point (e : ∀ z, HasDerivAt F (f z) z)
    (j : ∀ z, HasDerivAt G (g z) z)
    (kc : k^2 + k ≤ 1) (up : 0 < u) (uh : u ≤ h)
    (outer : h < f s + g t)
    (bad : jointMass F G s t u ≤ (u^2-(t-s)^2)/2) :
    ∃ z ∈ Icc 0 u, k*(z+|t-s|) < (f s-f (s-z)) + (g t-g (t-z)) := by
  by_contra! n
  have low := affine_minorant (joint_derivative e j s t)
    (f s+g t-k*|t-s|) (-k) up.le (fun z hz => by
      linarith only [n z hz])
  rw [show jointMass F G s t 0 = 0 by simp [jointMass]] at low
  have q := mul_le_mul_of_nonneg_right kc (sq_nonneg u)
  have w := sq_nonneg (|t-s|-k*u)
  linarith only [low,bad,q,w,sq_abs (t-s),
    mul_lt_mul_of_pos_right (uh.trans_lt outer) up]

theorem forced_rises (e : ∀ z, HasDerivAt F (f z) z)
    (j : ∀ z, HasDerivAt G (g z) z)
    (kn : 0 ≤ k) (kc : k^2 + k ≤ 1) (sp : 0 < S)
    (cuts : PairedCuts f g F G S) (cv : Continuous V)
    (budget : CoversRises f g V S) :
    k*S < V S - V 0 := by
  apply backward_sum cv sp
  intro T hT
  obtain ⟨s,t,h,u,m,hh,up,uh,o,_i,b⟩ := cuts T hT
  subst T
  obtain ⟨z,hz,d⟩ := forced_rise_point e j kc up uh o b
  have zp : 0 < z := by
    rcases hz.1.eq_or_lt with eq|p
    · rw [← eq,sub_zero,sub_zero,zero_add,sub_self,sub_self,add_zero] at d
      exact False.elim ((not_lt.mpr (mul_nonneg kn (abs_nonneg _))) d)
    exact p
  have lo := (sub_pos.mpr ((hz.2.trans uh).trans_lt hh)).le
  have ms := min_le_left s t
  have mt := min_le_right s t
  have sm := le_max_left s t
  have tm := le_max_right s t
  refine ⟨min s t-z,⟨lo,by linarith⟩,?_⟩
  rw [common_span]
  exact d.trans_le (budget (min s t-z) (max s t) (s-z) s (t-z) t
    lo hT.2 (by linarith) (by linarith) sm (by linarith) (by linarith) tm)

end SquarePeg.ArcReturn.PairedDepths
