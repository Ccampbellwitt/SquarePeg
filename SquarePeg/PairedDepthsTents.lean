import SquarePeg.PairedDepthsSupport
/-! Bounds on primitives from the two endpoint heights. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f F : ℝ → ℝ}

/-- The lower integral of an affine minorant via the mean value theorem. -/
theorem affine_minorant (e : ∀ z, HasDerivAt F (f z) z) {a b : ℝ}
    (u v : ℝ) (ab : a ≤ b) (bound : ∀ z ∈ Icc a b, u+v*z ≤ f z) :
    u*(b-a)+v*(b^2-a^2)/2 ≤ F b - F a := by
  let J := fun z => F z - (u*z + v*z^2/2)
  let j := fun z => f z - (u+v*z)
  have der (z : ℝ) : HasDerivAt J (j z) z := by
    have idz := hasDerivAt_id' z
    convert (e z).sub ((idz.const_mul u).add (((idz.pow 2).const_mul v).div_const 2)) using 1
    unfold j
    norm_num
    ring
  have ct : Continuous J := continuous_iff_continuousAt.mpr fun z => (der z).continuousAt
  rcases ab.eq_or_lt with eq|lt
  · subst b; simp
  obtain ⟨z,hz,c⟩ := exists_hasDerivAt_eq_slope J j lt ct.continuousOn (fun z _ => der z)
  have pos : 0 ≤ j z := sub_nonneg.mpr (bound z ⟨hz.1.le,hz.2.le⟩)
  rw [c,le_div_iff₀ (sub_pos.mpr lt)] at pos
  unfold J at pos
  linarith

theorem endpoint_tents (e : ∀ z, HasDerivAt F (f z) z)
    (hf : InCone f) (lip : ∀ u v, |f u - f v| ≤ |u-v|)
    {r s : ℝ} (rs : r ≤ s) :
    (f s ^ 2 + f r ^ 2)/2 - (max (f s + f r - (s-r)) 0)^2/4 ≤ F s - F r := by
  have rp := nonnegative_height hf r
  have sp := nonnegative_height hf s
  have slope := lip s r
  rw [abs_of_nonneg (sub_nonneg.mpr rs),abs_le] at slope
  have right (c : ℝ) (cs : c ≤ s) :
      (f s-s)*(s-c)+1*(s^2-c^2)/2 ≤ F s - F c := by
    apply affine_minorant e _ _ cs
    intro z hz
    have b := lip s z
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2),abs_le] at b
    linarith [b.2]
  have left (c : ℝ) (rc : r ≤ c) :
      (f r+r)*(c-r)+(-1)*(c^2-r^2)/2 ≤ F c - F r := by
    apply affine_minorant e _ _ rc
    intro z hz
    have b := lip z r
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_le] at b
    linarith [b.1]
  rcases le_total (f s+f r-(s-r)) 0 with dis | meet
  · rw [max_eq_right dis]
    have mid := affine_minorant e 0 0 (show r+f r ≤ s-f s by linarith)
      (fun z _ => by simpa using nonnegative_height hf z)
    linarith only [mid,left (r+f r) (by linarith),right (s-f s) (by linarith)]
  rw [max_eq_left meet]
  let c := (s+r+f r-f s)/2
  have rc : r ≤ c := by unfold c; linarith [slope.2]
  have cs : c ≤ s := by unfold c; linarith [slope.1]
  have l := left c rc
  have j := right c cs
  unfold c at l j
  linarith only [l,j]

/-- A chord bound proved from the two mean value slopes. -/
theorem lower_chord {J j : ℝ → ℝ} (e : ∀ z, HasDerivAt J (j z) z)
    (mono : Antitone j) {h u : ℝ} (u0 : 0 ≤ u) (uh : u ≤ h) :
    (h-u)*J 0 + u*J h ≤ h*J u := by
  rcases u0.eq_or_lt with eq|lp
  · subst u; simp
  rcases uh.eq_or_lt with eq|up
  · subst u; simp
  have ct : Continuous J := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  obtain ⟨a,ha,A⟩ := exists_hasDerivAt_eq_slope J j lp ct.continuousOn (fun z _ => e z)
  obtain ⟨b,hb,B⟩ := exists_hasDerivAt_eq_slope J j up ct.continuousOn (fun z _ => e z)
  have m := mono (le_trans ha.2.le hb.1.le)
  rw [A,B,div_le_div_iff₀ (sub_pos.mpr up) (sub_pos.mpr lp)] at m
  linarith

end SquarePeg.ArcReturn.PairedDepths
