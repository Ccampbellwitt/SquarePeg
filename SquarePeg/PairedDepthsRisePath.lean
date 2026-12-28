import SquarePeg.PairedDepthsRise
/-! Positive paths with arbitrarily steep decreases of the chosen arm. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g F G : ℝ → ℝ} {T x h D A v m u : ℝ}

theorem initial_fraction (hf : InCone f) (e : ∀ z, HasDerivAt F (f z) z)
    (rise : RiseBound f) (s : ℝ) (un : 0 ≤ u) :
    2*u*f s/3 - 4*u^2/27 ≤ F s - F (s-u) := by
  have l := affine_minorant e (f s-2/3*s) (2/3) (show s-2*u/3 ≤ s by linarith)
    (fun z hz => by linarith [rise z s hz.2])
  have j := affine_minorant e 0 0 (show s-u ≤ s-2*u/3 by linarith)
    (fun z _ => by simpa using nonnegative_height hf z)
  linarith only [l,j]

theorem scale_quadratic (hp : 0 < h) (un : 0 ≤ u) (uh : u ≤ h) (mn : 0 ≤ m)
    (full : h^2/400 ≤ 2*h*A/3 - 4*h^2/27 + h*v - (1+m)*h^2/2 + D^2/2) :
    u*h/400 ≤ 2*u*A/3 - 4*u^2/27 + u*v - (1+m)*u^2/2 + D^2/2 := by
  have j := mul_nonneg (mul_nonneg un hp.le) (sub_nonneg.mpr uh)
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left full un,j,mul_nonneg mn j,
    mul_nonneg (sub_nonneg.mpr uh) (sq_nonneg D)]

theorem rise_shortening (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (rise : RiseBound f) (mn : 0 ≤ m) (upper : m ≤ g T / T + 1/250)
    (support : ∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z)
    (d : armShift f T x D = 0) (out : 0 ≤ axisGap f g T x D)
    (q : endGap f g T x D = 0) (un : 0 ≤ u) (uh : u ≤ T-x) :
    u*(T-x)/400 ≤ potential F G T (T-u) D := by
  obtain ⟨xp,hp,dh,depth⟩ := depth_pair hf hg tp d out q
  have ov := (exit_height_data hf hg tp d out q).2.2.2.2
  have k := rise_floor hp tp (nonnegative_height hg T) (nonnegative_height hf (T-D))
    dh depth upper ov
  have a := scale_quadratic hp un uh mn k
  have b := profile_lower j support F D un (show u ≤ T by linarith)
  unfold lowerProfile at b
  linarith only [a,b,initial_fraction hf e rise (T-D) un]

theorem one_sided_cut (hf : InCone f) (hg : InCone g) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (rise : RiseBound f) {S : ℝ} (sp : 0 < S) :
    ∃ T ∈ Ioc 0 S, ∀ x D, armShift f T x D = 0 → 0 ≤ axisGap f g T x D →
      endGap f g T x D = 0 → ∀ u ∈ Ioc 0 (T-x),
        0 < potential F G T (T-u) D ∧ u*(T-x)/400 ≤ potential F G T (T-u) D := by
  obtain ⟨T,hT,m,mn,b,r⟩ := support_with_slack (by norm_num : (0:ℝ) < 1/250) hg cg sp
  refine ⟨T,hT,?_⟩
  intro x D d out q u hu
  have k := rise_shortening hf hg hT.1 e j rise mn b r d out q hu.1.le hu.2
  have up := hu.1
  have hp := lt_of_lt_of_le up hu.2
  exact ⟨lt_of_lt_of_le (by positivity) k,k⟩

end SquarePeg.ArcReturn.PairedDepths
