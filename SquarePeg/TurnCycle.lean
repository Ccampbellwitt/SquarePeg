import SquarePeg.TurnParity
import SquarePeg.TurnStokes

/-!
# Four quarter turns

A cycle consists of four cubes joined in the first coordinate.
Under continuous variation of the cycle, the contributions of its
internal walls cancel. If the initial cycle repeats the same defect
and flips the test each quarter, its index is two modulo four.
-/

noncomputable section
namespace SquarePeg.TurnIndex
open Real Grid AlignedIncidence Filter
open scoped unitInterval

def cycle (G : ℕ → Cube → Value) (n : ℕ) : ℝ :=
  index (G 0) n + index (G 1) n + index (G 2) n + index (G 3) n

def charged (G : ℕ → Cube → Value) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ m : ℤ, cycle G n = 4 * (m:ℝ) + 2

/-- Reversing the second component of a value leaves test increments
unchanged. The convention at zero is invariant as well. -/
def reflect (v : Value) : Value := (v.1,-v.2)

private theorem bearing_neg {v : ℂ} (hv : v ≠ 0) :
    bearing (-v) = Circle.exp π * bearing v := by
  have rad (u : ℂ) : (‖u‖ : ℂ) * (bearing u : ℂ) = u :=
    Complex.norm_mul_exp_arg_mul_I _
  apply Circle.ext
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul, mul_neg, rad]
  simpa only [norm_neg] using rad (-v)

theorem step_reflect (a b : Value) : step (reflect a) (reflect b) = step a b := by
  simp only [step,reflect, neg_eq_zero]
  split
  · rfl
  · rename_i h
    obtain ⟨ha,hb⟩ := not_or.mp h
    rw [delta,delta,bearing_neg ha,bearing_neg hb,mul_div_mul_left_eq_div]

theorem index_reflect (G : Cube → Value) (n : ℕ) :
    index (reflect ∘ G) n = index G n := by
  simp only [index,total,entry,sample,Function.comp_apply,form,step_reflect,
    show ∀ a b c d, flux (reflect a) (reflect b) (reflect c) (reflect d) =
      flux a b c d from fun _ _ _ _ => rfl]

theorem constant_zero {G : Cube → Value} {z : ℂ} (h : ∀ x, (G x).2 = z) (n : ℕ) :
    index G n = 0 := by
  have e (x y : Cube) : step (G x) (G y) = 0 := by simp [step,h,delta]
  simp only [index,total,entry,sample,form,e,zero_mul,sub_zero,add_zero,Finset.sum_const_zero]

theorem charged_of_quarter {G : ℕ → Cube → Value}
    (cg : Continuous (G 0)) (hs : Safe (G 0))
    (seam : ∀ j k : I, G 0 (1,j,k) = reflect (G 0 (0,j,k)))
    (shift : ∀ i, G (i+1) = reflect ∘ G i)
    (hw : ∀ᶠ n : ℕ in atTop, weight (fun _ => 1) (G 0) n 0 = -1) :
    charged G := by
  have h := half_index cg hs (fun j k => by rw [seam]; rfl)
    (fun j k => by rw [seam]; rfl) hw
  filter_upwards [h] with n hm
  obtain ⟨m,he⟩ := hm
  refine ⟨m,?_⟩
  rw [cycle,shift 2,index_reflect,shift 1,index_reflect,shift 0,index_reflect,he]
  ring

theorem move {H : ℕ → Hyper → Value} (ch : ∀ i, Continuous (H i))
    (hs : ∀ i t, Safe (slice (H i) t))
    (join : ∀ i, wall (H i) 1 = wall (H (i+1)) 0)
    (last : H 4 = H 0) :
    ∀ᶠ n : ℕ in atTop,
      cycle (fun i => slice (H i) 1) n = cycle (fun i => slice (H i) 0) n := by
  have h (i) := homotopy (ch i) (hs i)
  filter_upwards [h 0,h 1,h 2,h 3] with n h₀ h₁ h₂ h₃
  rw [join 0] at h₀
  rw [join 1] at h₁
  rw [join 2] at h₂
  rw [join 3, last] at h₃
  unfold cycle
  linarith only [h₀,h₁,h₂,h₃]

theorem propagate {H : ℕ → Hyper → Value} (ch : ∀ i, Continuous (H i))
    (hs : ∀ i t, Safe (slice (H i) t))
    (join : ∀ i, wall (H i) 1 = wall (H (i+1)) 0)
    (last : H 4 = H 0) (h : charged (fun i => slice (H i) 0)) :
    charged (fun i => slice (H i) 1) := by
  filter_upwards [move ch hs join last,h] with n eq hin
  rwa [eq]

theorem no_constant {G : ℕ → Cube → Value} (h : charged G)
    {z : ℂ} (e : ∀ i x, (G i x).2 = z) : False := by
  obtain ⟨n,m,he⟩ := h.exists
  rw [cycle,constant_zero (e 0),constant_zero (e 1),constant_zero (e 2),
    constant_zero (e 3)] at he
  have h' : 2 * (m:ℝ) = -1 := by linarith
  have : 2 * m = -1 := by exact_mod_cast h'
  omega

end SquarePeg.TurnIndex
end
