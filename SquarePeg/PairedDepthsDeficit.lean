import SquarePeg.PairedDepthsBox

/-! A failed shortening forces a quantitative deficit of the mean height.
Only the antecedent that supplies the failed path comes from the paper. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g F G : ℝ → ℝ} {T x h m u v D A B : ℝ}

theorem mean_budget (hp : 0 < h) (tp : 0 < T) (vp : 0 ≤ v)
    (dh : -h ≤ D) (depth : 3*h+D ≤ 2*T) (upper : m ≤ v/T + 1/250)
    (mn : 0 ≤ m) (up : 0 < u) (uh : u ≤ h)
    (low : u*B + u*v - (1+m)*u^2/2 + D^2/2 ≤ 0) :
    h*B + v*(2*h/3-max (-D) 0/6) + D^2/2 ≤ 251/500*h^2 := by
  have c := slope_charge hp tp vp dh depth upper
  have full : h*B + h*v - (1+m)*h^2/2 + D^2/2 ≤ 0 := by
    have i := mul_nonneg (mul_nonneg up.le hp.le) (sub_nonneg.mpr uh)
    apply le_of_mul_le_mul_left _ up
    linarith only [mul_nonpos_of_nonneg_of_nonpos hp.le low,i,mul_nonneg mn i,
      mul_nonneg (sub_nonneg.mpr uh) (sq_nonneg D)]
  linarith only [full,c]

theorem mean_deficit (hp : 0 < h) (vp : 0 ≤ v) (bn : 0 ≤ B)
    (dh : -h ≤ D) (out : h-A ≤ v)
    (budget : h*B + v*(2*h/3-max (-D) 0/6) + D^2/2 ≤ 251/500*h^2) :
    B+v < 77/100*h ∧ B+23/100*h < A ∧ B ≤ 251/500*A := by
  let c := 2*h/3-max (-D) 0/6
  have cn : h/2 ≤ c := by
    unfold c
    linarith [show max (-D) 0 ≤ h from max_le (by linarith) hp.le]
  have cm : c ≤ 2*h/3 := by unfold c; linarith [le_max_right (-D) (0:ℝ)]
  have z : ∀ w : ℝ, 0 ≤ w → w*h*c + D^2/2 ≥ 2*w*h^2/3 - (w*h)^2/72 := by
    intro w _
    unfold c
    rcases le_total 0 D with pos|neg
    · rw [max_eq_right (by linarith : -D ≤ 0)]
      linarith only [sq_nonneg D,sq_nonneg (w*h)]
    rw [max_eq_left (by linarith : 0 ≤ -D)]
    linarith only [sq_nonneg (6*D+w*h)]
  have prior : h*B + v*c + D^2/2 ≤ 251/500*h^2 := budget
  have total : B+v < 77/100*h := by
    by_contra! n
    have t := mul_le_mul_of_nonneg_right n (le_trans (half_pos hp).le cn)
    have add := mul_le_mul_of_nonneg_left (le_trans cm (show 2*h/3 ≤ h by linarith only [hp])) bn
    have zz := z (77/100) (by norm_num)
    dsimp [c] at prior add t zz
    linarith only [prior,t,add,zz,sq_pos_of_pos hp]
  refine ⟨total,by linarith,?_⟩
  have aux : 251/500*h*v ≤ v*c + D^2/2 := by
    rcases le_total (251/500*h) c with small|big
    · linarith only [mul_le_mul_of_nonneg_left small vp,sq_nonneg D]
    have vh : v ≤ h := by linarith
    have t := mul_le_mul_of_nonneg_right vh (sub_nonneg.mpr big)
    linarith only [z 1 (by norm_num),t,sq_nonneg h]
  apply le_of_mul_le_mul_left _ hp
  linarith only [prior,aux,mul_le_mul_of_nonneg_left out hp.le]

theorem actual_mean_deficit (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (mn : 0 ≤ m) (upper : m ≤ g T / T + 1/250)
    (support : ∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z)
    (d : armShift f T x D = 0) (out : 0 ≤ axisGap f g T x D)
    (q : endGap f g T x D = 0) (up : 0 < u) (uh : u ≤ T-x)
    (bad : potential F G T (T-u) D ≤ 0) :
    let avg := (F (T-D) - F (T-D-u))/u
    avg + g T < 77/100*(T-x) ∧ avg + 23/100*(T-x) < f (T-D) ∧
      avg ≤ 251/500*f (T-D) := by
  obtain ⟨xp,hp,dh,depth⟩ := depth_pair hf hg tp d out q
  have ov := (exit_height_data hf hg tp d out q).2.2.2.2
  have low := profile_lower j support F D up.le (show u ≤ T by linarith)
  have pos := affine_minorant e 0 0 (show T-D-u ≤ T-D by linarith)
    (fun z _ => by simpa using nonnegative_height hf z)
  have bn : 0 ≤ (F (T-D) - F (T-D-u))/u :=
    div_nonneg (by linarith only [pos]) up.le
  apply mean_deficit hp (nonnegative_height hg T) bn dh ov
  apply mean_budget hp tp (nonnegative_height hg T) dh depth upper mn up uh
  rw [mul_div_cancel₀ _ up.ne']
  exact low.trans bad

end SquarePeg.ArcReturn.PairedDepths
