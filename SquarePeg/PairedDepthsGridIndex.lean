import SquarePeg.PairedDepthsGridRoot
import SquarePeg.PairedDepthsIndex

/-!
# Reading the local angular index on any admissible transverse cut

After clockwise rotation, the scalar grid equations are (-A,N) with
mask B < 0. The grid count has sign opposite to the index in increasing
first mark, and is multiplied by 2π.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Real Grid Filter AlignedIncidence Set
open scoped unitInterval

def clockwise (z : ℂ) := -Complex.I*z

theorem clockwise_cont : Continuous clockwise := by unfold clockwise; fun_prop

theorem clockwise_ne {z : ℂ} (h : z ≠ 0) : clockwise z ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h

@[simp] theorem clockwise_im (z : ℂ) : (clockwise z).im = -z.re := by
  simp [clockwise,Complex.mul_im]

@[simp] theorem clockwise_re (z : ℂ) : (clockwise z).re = z.im := by
  simp [clockwise,Complex.mul_re]

theorem clockwise_lift {z : ℂ} {a : ℝ} (nz : z ≠ 0) (e : Circle.exp a = bearing z) :
    Circle.exp (a - π/2) = bearing (clockwise z) := by
  rw [clockwise,Mirror.bearing_mul (neg_ne_zero.mpr Complex.I_ne_zero) nz,
    show bearing (-Complex.I) = Circle.exp (-(π/2)) by rw [bearing,Complex.arg_neg_I],
    sub_eq_add_neg,Circle.exp_add,e,mul_comm]

variable {V : Face → ℂ} {N : Face → ℝ} {v : ℝ → ℝ → ℂ} {L : ℝ} {k : ℤ}
  {c : I → ℝ × ℝ}

def along (v : ℝ → ℝ → ℂ) (c : I → ℝ × ℝ) (t : I) := clockwise (v (c t).1 (c t).2)

theorem IndexedLift.grid (w : IndexedLift v L k) (cc : Continuous c)
    (mem : ∀ t, c t ∈ chart L) (a : (c 0).1 = 0) (b : (c 1).2 = 0)
    (D : RootData V N (along v c)) :
    ∀ᶠ n : ℕ in atTop, Odd n → signedGrid V N n = -((k:ℝ)*(2*π)) := by
  let φ := fun t => w.angle (c t) - π/2
  have cp : Continuous φ := (w.continuous.comp_continuous cc mem).sub continuous_const
  have lift (u) : Circle.exp (φ u) = bearing (along v c u) :=
    clockwise_lift (w.nonzero _ (mem u)) (w.lift _ (mem u))
  have z : c 0 = (0,(c 0).2) := Prod.ext a rfl
  have o : c 1 = ((c 1).1,0) := Prod.ext rfl b
  have lv : 0 < (c 0).2 := by simpa [a] using (mem 0).2.2
  have rh : 0 < (c 1).1 := by simpa [b] using (mem 1).2.2
  have ia := w.vertical _ ⟨lv,(mem 0).2.1.2⟩
  have ib := w.horizontal _ ⟨rh,(mem 1).1.2⟩
  rw [← z] at ia
  rw [← o] at ib
  have start : southCount (along v c) φ 0 = 0 := by
    have range : φ 0 - ((0:ℤ):ℝ)*(2*π) ∈ Ioc (-π) π := by
      unfold φ
      norm_num
      exact ⟨by linarith only [ia.1,pi_pos],by linarith only [ia.2,pi_pos]⟩
    simpa using south_count_at (lift 0) range
  have finish : southCount (along v c) φ 1 = (k:ℝ)*(2*π) :=
    south_count_at (lift 1) (by
      unfold φ
      exact ⟨by linarith only [ib.1],by linarith only [ib.2,pi_pos]⟩)
  filter_upwards [D.flatten,flat_count D.path D.nz cp lift] with n eq h
  intro odd
  rw [eq,h odd,start,finish,zero_sub]

theorem equal_grid_index {U : Face → ℂ} {M : Face → ℝ} {j : ℤ}
    (first : ∀ᶠ n : ℕ in atTop, Odd n → signedGrid V N n = -((k:ℝ)*(2*π)))
    (last : ∀ᶠ n : ℕ in atTop, Odd n → signedGrid U M n = -((j:ℝ)*(2*π)))
    (eq : ∀ᶠ n : ℕ in atTop, signedGrid V N n = signedGrid U M n) : k = j := by
  have e : -((k:ℝ)*(2*π)) = -((j:ℝ)*(2*π)) := by
    apply odd_compare
    filter_upwards [first,last,eq] with n a b c
    exact fun h => (a h).symm.trans (c.trans (b h))
  have r := mul_right_cancel₀ (by positivity : 2*π ≠ 0) (neg_injective e)
  exact_mod_cast r

end SquarePeg.ArcReturn.PairedDepths
end
