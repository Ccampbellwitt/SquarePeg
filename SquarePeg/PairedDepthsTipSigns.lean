import SquarePeg.PairedDepthsTip
import SquarePeg.PairedDepthsGridIndex

/-! # The rotated square test in graph coordinates -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O E : ℂ} {d : Circle} {f g : ℝ → ℝ}
  {L a b S T : ℝ}


def rotOuter (f g : ℝ → ℝ) (a b : ℝ) := clockwise (outerVector f g a b)

/-- At the fourth point replace the upper graph test by the lower one.
Its imaginary coordinate is unchanged from the rotated outer field. -/
def lowerTest (f g : ℝ → ℝ) (a b : ℝ) :=
  coords (g b+(b-a)+f (b-(f a+g b))) (-(leftChange f a b (f a+g b)))

@[simp] theorem rot_re (f g : ℝ → ℝ) (a b : ℝ) :
    (rotOuter f g a b).re = rightChange g a b (f a+g b) := by
  simp [rotOuter,outerVector,changes]

@[simp] theorem rot_im (f g : ℝ → ℝ) (a b : ℝ) :
    (rotOuter f g a b).im = -leftChange f a b (f a+g b) := by
  simp [rotOuter,outerVector,changes]

@[simp] theorem lower_re (f g : ℝ → ℝ) (a b : ℝ) :
    (lowerTest f g a b).re = g b+(b-a)+f (b-(f a+g b)) := by
  simp [lowerTest]

@[simp] theorem lower_im (f g : ℝ → ℝ) (a b : ℝ) :
    (lowerTest f g a b).im = (rotOuter f g a b).im := by
  simp [lowerTest]

theorem third_local (d : Circle) (E : ℂ) (a b u v : ℝ) :
    third (localPoint d E a (-u)) (localPoint d E b v) =
      localPoint d E (a-(u+v)) (-u+(b-a)) := by
  unfold third localPoint coords
  push_cast
  linear_combination -(d : ℂ) * ((u:ℂ)+v) * Complex.I_mul_I

theorem fourth_local (d : Circle) (E : ℂ) (a b u v : ℝ) :
    fourth (localPoint d E a (-u)) (localPoint d E b v) =
      localPoint d E (b-(u+v)) (v+(b-a)) := by
  unfold fourth localPoint coords
  push_cast
  linear_combination -(d : ℂ) * ((u:ℂ)+v) * Complex.I_mul_I

theorem field_re (ρ : ℂ → ℝ) (d : Circle) (E : ℂ) (f g : ℝ → ℝ) (a b : ℝ) :
    (field ρ d E f g a b).re =
      -ρ (localPoint d E (b-(f a+g b)) (g b+(b-a))) := by
  simp [field,residual,Complex.mul_re,Complex.mul_im,fourth_local]

theorem field_im (ρ : ℂ → ℝ) (d : Circle) (E : ℂ) (f g : ℝ → ℝ) (a b : ℝ) :
    (field ρ d E f g a b).im =
      ρ (localPoint d E (a-(f a+g b)) (-f a+(b-a))) := by
  simp [field,residual,Complex.mul_re,Complex.mul_im,third_local]

theorem field_cont (s : Setting γ ρ O) (p : Patch γ ρ d E f g L) :
    Continuous (Function.uncurry (field ρ d E f g)) := by
  have cr := s.sign
  have cf := p.cf
  have cg := p.cg
  unfold Function.uncurry field residual third fourth localPoint coords
  fun_prop

theorem lower_cont (p : Patch γ ρ d E f g L) :
    Continuous (Function.uncurry (lowerTest f g)) := by
  have cf := p.cf
  have cg := p.cg
  unfold Function.uncurry lowerTest leftChange coords
  fun_prop

theorem Patch.tip_bounds (p : Patch γ ρ d E f g L) (c : (a,b) ∈ chart L) :
    |a-(f a+g b)| < 8*L ∧ |-f a+(b-a)| < 8*L ∧
    |b-(f a+g b)| < 8*L ∧ |g b+(b-a)| < 8*L := by
  obtain ⟨⟨an,al⟩,⟨bn,bl⟩,_⟩ := c
  have fa := nonnegative_height p.left a
  have gb := nonnegative_height p.right b
  have u : f a ≤ a := an.eq_or_lt.elim
    (fun h => (p.left.1 a h.ge).le.trans an) (fun h => (p.left.2 a h).2.le)
  have v : g b ≤ b := bn.eq_or_lt.elim
    (fun h => (p.right.1 b h.ge).le.trans bn) (fun h => (p.right.2 b h).2.le)
  simp only [abs_lt]
  have l := p.size
  dsimp only at an al bn bl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem field_nonzero (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (q : ℝ × ℝ) (c : q ∈ chart L) : field ρ d E f g q.1 q.2 ≠ 0 := by
  obtain ⟨a,b⟩ := q
  have h := chart_positive p.left p.right c
  obtain ⟨⟨an,al⟩,⟨bn,bl⟩,_⟩ := c
  dsimp only at an al bn bl
  have u : f a ≤ a := an.eq_or_lt.elim
    (fun h => (p.left.1 a h.ge).le.trans an) (fun h => (p.left.2 a h).2.le)
  have v : g b ≤ b := bn.eq_or_lt.elim
    (fun h => (p.right.1 b h.ge).le.trans bn) (fun h => (p.right.2 b h).2.le)
  have l := p.size
  have fa := nonnegative_height p.left a
  have gb := nonnegative_height p.right b
  have hu := (p.zero a (-f a) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    (abs_lt.mpr ⟨by linarith,by linarith⟩)).mpr ⟨an,Or.inl rfl⟩
  have hv := (p.zero b (g b) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    (abs_lt.mpr ⟨by linarith,by linarith⟩)).mpr ⟨bn,Or.inr rfl⟩
  have ne : localPoint d E b (g b) ≠ localPoint d E a (-f a) := by
    intro eq
    have w := mul_left_cancel₀ d.coe_ne_zero (sub_right_inj.mp eq)
    have i := congrArg Complex.im w
    simp only [coords_im] at i
    linarith only [h,i]
  exact mul_ne_zero Complex.I_ne_zero (fun z => s.miss (square_of_zero s.bd hu hv ne z))

end SquarePeg.ArcReturn.PairedDepths.Localization
end
