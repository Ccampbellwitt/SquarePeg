import SquarePeg.PairedDepthsJoint
/-! Height estimates between two rays. This module needs no secant bound. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {T x h D A B v m u a b r s : ℝ}

theorem sector_average (e : ∀ z, HasDerivAt F (f z) z)
    (ap : 0 < a) (ratio : 27/50*b ≤ a)
    (rs : 0 < r) (sp : 0 < s)
    (un : 0 ≤ u) (uh : u ≤ s-r)
    (lower : ∀ z ∈ Icc r s, a*z ≤ f z)
    (ls : f s ≤ b*s) (lr : f r ≤ b*r) :
    (27/50)*(f s + f r)*u/2 ≤ F s - F (s-u) := by
  have low := affine_minorant e 0 a (show s-u ≤ s by linarith)
    (fun z hz => by simpa using lower z ⟨by linarith [hz.1],hz.2⟩)
  have mid : 27/50*(f s+f r) ≤ a*(s+r) := by
    linarith [mul_le_mul_of_nonneg_right ratio (show 0 ≤ s+r by linarith)]
  linarith only [low,mul_le_mul_of_nonneg_right mid un,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right uh un) ap.le]

theorem sector_floor (hp : 0 < h) (tp : 0 < T) (vp : 0 ≤ v)
    (ap : 0 ≤ A) (dh : -h ≤ D) (depth : 3*h+D ≤ 2*T)
    (upper : m ≤ v/T + 1/250) (out : h-A ≤ v) (eq : D = A-B) :
    h^2/1000 ≤ 27/50*(A+B)*h/2 + h*v - (1+m)*h^2/2 + D^2/2 := by
  have c := slope_charge hp tp vp dh depth upper
  have n : 0 ≤ 2*h/3-max (-D) 0/6 := by
    have t : max (-D) 0 ≤ h := max_le (by linarith) hp.le
    linarith
  have k : (27/50)*(h-A)*h + (27/100)*D*h ≤
      v*(2*h/3-max (-D) 0/6) + (27/100)*max D 0*h := by
    rcases le_total 0 D with pos|neg
    · rw [max_eq_left pos,max_eq_right (by linarith : -D ≤ 0)]
      linarith [mul_le_mul_of_nonneg_right out hp.le,mul_nonneg vp hp.le]
    rw [max_eq_right neg,max_eq_left (by linarith : 0 ≤ -D)]
    rcases le_total A h with ah|ha
    · rw [max_eq_left (by linarith : 0 ≤ -D)] at n
      linarith [mul_le_mul_of_nonneg_right out n,
        mul_nonneg (sub_nonneg.mpr ah) hp.le,mul_nonpos_of_nonneg_of_nonpos ap neg,
        mul_nonpos_of_nonpos_of_nonneg neg hp.le]
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hp.le,
      mul_nonpos_of_nonpos_of_nonneg neg hp.le,
      mul_nonneg vp (show 0 ≤ 2*h/3- -D/6 by linarith)]
  have u : D^2/2 - (27/100)*max D 0*h ≥ -(27/100*h)^2/2 := by
    rcases le_total 0 D with pos|neg
    · rw [max_eq_left pos]
      linarith [sq_nonneg (D-27/100*h)]
    rw [max_eq_right neg]
    linarith [sq_nonneg D,sq_nonneg h]
  linarith only [c,k,u,sq_nonneg h,congrArg (fun z => z*h) eq]

theorem sector_shortening (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ap : 0 < a) (ratio : 27/50*b ≤ a)
    (sector : ∀ z, 0 < z → z ≤ T-D → a*z ≤ f z ∧ f z ≤ b*z)
    (mn : 0 ≤ m) (upper : m ≤ g T / T + 1/250)
    (support : ∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z)
    (d : armShift f T x D = 0) (out : 0 ≤ axisGap f g T x D)
    (q : endGap f g T x D = 0) (un : 0 ≤ u) (uh : u ≤ T-x) :
    u*(T-x)/1000 ≤ potential F G T (T-u) D := by
  obtain ⟨xp,hp,dh,depth⟩ := depth_pair hf hg tp d out q
  have ov := (exit_height_data hf hg tp d out q).2.2.2.2
  have rp := (south_is_real hf hg tp d q.le).2
  have sp := positive_first_mark hf tp d
  have rs : x-D ≤ T-D := by linarith
  have full := sector_floor hp tp (nonnegative_height hg T)
    (nonnegative_height hf (T-D)) dh depth upper ov
    (show D = f (T-D) - f (x-D) by unfold armShift at d; linarith)
  have avg := sector_average e ap ratio rp sp un (show u ≤ T-D-(x-D) by linarith)
    (fun z hz => (sector z (rp.trans_le hz.1) hz.2).1)
    (sector _ sp le_rfl).2 (sector _ rp rs).2
  have low := profile_lower j support F D un (show u ≤ T by linarith)
  unfold lowerProfile at low
  have v := mul_nonneg (mul_nonneg un hp.le) (sub_nonneg.mpr uh)
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left full un,mul_le_mul_of_nonneg_left avg hp.le,
    mul_le_mul_of_nonneg_left low hp.le,v,mul_nonneg mn v,
    mul_nonneg (sub_nonneg.mpr uh) (sq_nonneg D)]

end SquarePeg.ArcReturn.PairedDepths
