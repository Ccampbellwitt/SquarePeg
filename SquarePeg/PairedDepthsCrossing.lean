import SquarePeg.StripLift

/-!
# A crossing from a specified lift on one edge

A homotopy can start with a prescribed real lift. If two values of that
lift straddle the southwest direction, the direction cannot disappear
through the other three edges without a zero. The parameter space along
the initial edge need only be preconnected.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Real Set AlignedIncidence
open scoped unitInterval

def coords (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

@[simp] theorem coords_re (a b : ℝ) : (coords a b).re = a := by simp [coords]
@[simp] theorem coords_im (a b : ℝ) : (coords a b).im = b := by simp [coords]

variable {X : Type*} [TopologicalSpace X]

theorem coords_cont {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g) :
    Continuous (fun x => coords (f x) (g x)) :=
  (Complex.continuous_ofReal.comp cf).add
    ((Complex.continuous_ofReal.comp cg).mul continuous_const)

/-- Angle in radians on the third quadrant bisector. -/
def southwest : ℝ := π / 4 + π

theorem southwest_sign {z : ℂ} (nz : z ≠ 0) (hz : Circle.exp southwest = bearing z) :
    z.re = z.im ∧ z.re < 0 ∧ z.im < 0 := by
  have h := Exchange.radial z
  rw [← hz, Circle.coe_exp] at h
  have l := congrArg Complex.re h
  have r := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, southwest, cos_add_pi, sin_add_pi,
    cos_pi_div_four, sin_pi_div_four] at l r
  have a : 0 < ‖z‖ := norm_pos_iff.mpr nz
  rw [← l, ← r]
  have neg : ‖z‖ * -(√2 / 2) < 0 := mul_neg_of_pos_of_neg a (by
    exact neg_lt_zero.mpr (by positivity))
  exact ⟨rfl, neg, neg⟩

/-- Lift the homotopy with the *given* initial branch, including its
integer shift. -/
theorem extend_argument {v : X × I → ℂ} {φ : X → ℝ}
    (cv : Continuous v) (nv : ∀ p, v p ≠ 0)
    (cφ : Continuous φ) (base : ∀ x, Circle.exp (φ x) = bearing (v (x,0))) :
    ∃ ψ : X × I → ℝ, Continuous ψ ∧ (∀ p, Circle.exp (ψ p) = bearing (v p)) ∧
      ∀ x, ψ (x,0) = φ x := by
  let f := fun p : (X × I) × I =>
    bearing (v (p.1.1,min p.1.2 p.2)) / bearing (v (p.1.1,0))
  have cf : Continuous f :=
    ((continuous_bearing cv nv).comp (show Continuous
      (fun p : (X × I) × I => (p.1.1,min p.1.2 p.2)) by fun_prop)).div'
      ((continuous_bearing cv nv).comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_const))
  obtain ⟨l,cl,el⟩ := ChordAngle.terminal_lift f cf (by
    intro p
    simp [f,min_eq_right (show (0:I) ≤ p.2 from bot_le)])
  have ee (p : X × I) : Circle.exp (l p) = bearing (v p) / bearing (v (p.1,0)) := by
    simpa [f,min_eq_left (show p.2 ≤ (1:I) from le_top)] using el p
  refine ⟨fun p => l p - l (p.1,0) + φ p.1,
    (cl.sub (cl.comp (continuous_fst.prodMk continuous_const))).add
      (cφ.comp continuous_fst), ?_, by simp⟩
  intro p
  simp only [Circle.exp_add,Circle.exp_sub,ee,base]
  rw [div_self',div_one,div_mul_cancel]

theorem above_ray [PreconnectedSpace X] {v : X → ℂ} {φ : X → ℝ}
    (nv : ∀ x, v x ≠ 0) (cφ : Continuous φ)
    (lift : ∀ x, Circle.exp (φ x) = bearing (v x))
    (side : ∀ x, 0 ≤ (v x).re) {a : X} (ha : southwest < φ a) (b : X) :
    southwest < φ b := by
  by_contra! h
  obtain ⟨x,hx⟩ := intermediate_value_univ b a cφ (show southwest ∈ Icc _ _ from ⟨h,ha.le⟩)
  exact (southwest_sign (nv x) (hx ▸ lift x)).2.1.not_le (side x)

theorem below_ray [PreconnectedSpace X] {v : X → ℂ} {φ : X → ℝ}
    (nv : ∀ x, v x ≠ 0) (cφ : Continuous φ)
    (lift : ∀ x, Circle.exp (φ x) = bearing (v x))
    (side : ∀ x, 0 ≤ (v x).im) {a : X} (ha : φ a < southwest) (b : X) :
    φ b < southwest := by
  by_contra! h
  obtain ⟨x,hx⟩ := intermediate_value_univ a b cφ (show southwest ∈ Icc _ _ from ⟨ha.le,h⟩)
  exact (southwest_sign (nv x) (hx ▸ lift x)).2.2.not_le (side x)

/-- Along the first side the real part stays nonnegative, along the
other the imaginary part does. A nonnegative sum suffices on the lid. -/
theorem crossing_zero [PreconnectedSpace X] {v : X × I → ℂ} {φ : X → ℝ}
    (cv : Continuous v) (cφ : Continuous φ)
    (base : ∀ x, Circle.exp (φ x) = bearing (v (x,0))) {a b : X}
    (hi : southwest < φ a) (lo : φ b < southwest)
    (first : ∀ t, 0 ≤ (v (a,t)).re) (last : ∀ t, 0 ≤ (v (b,t)).im)
    (lid : ∀ x, 0 ≤ (v (x,1)).re + (v (x,1)).im) :
    ∃ p, v p = 0 := by
  by_contra! miss
  obtain ⟨ψ,cψ,eψ,start⟩ := extend_argument cv miss cφ base
  have hi' : southwest < ψ (a,1) :=
    above_ray (fun t => miss (a,t)) (cψ.comp (continuous_const.prodMk continuous_id))
      (fun t => eψ (a,t)) first (a := 0) (by simpa [start] using hi) 1
  have lo' : ψ (b,1) < southwest :=
    below_ray (fun t => miss (b,t)) (cψ.comp (continuous_const.prodMk continuous_id))
      (fun t => eψ (b,t)) last (a := 0) (by simpa [start] using lo) 1
  obtain ⟨x,hx⟩ := intermediate_value_univ b a
    (cψ.comp (continuous_id.prodMk (continuous_const (y := (1:I)))))
    (show southwest ∈ Icc _ _ from ⟨lo'.le,hi'.le⟩)
  change ψ (x,1) = southwest at hx
  have h := southwest_sign (miss (x,1)) (hx ▸ eψ (x,1))
  linarith only [h.2.1,h.2.2,lid x]

end SquarePeg.ArcReturn.PairedDepths
end
