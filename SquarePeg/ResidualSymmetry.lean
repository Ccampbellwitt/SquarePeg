import Mathlib

/-!
# Four-vertex residual symmetry

Algebraic lemmas for the four signed boundary residuals used in the
Square Peg research notes (phases 50–55).

These are identities for arbitrary real values, not an existence proof
for an inscribed square.
-/

namespace SquarePeg

noncomputable def residualAverage (g₀ g₁ g₂ g₃ : ℝ) : ℝ :=
  (g₀ + g₁ + g₂ + g₃) / 4

noncomputable def residualOpposite₀ (g₀ g₂ : ℝ) : ℝ :=
  (g₀ - g₂) / 2

noncomputable def residualOpposite₁ (g₁ g₃ : ℝ) : ℝ :=
  (g₁ - g₃) / 2

noncomputable def residualAlternating (g₀ g₁ g₂ g₃ : ℝ) : ℝ :=
  (g₀ - g₁ + g₂ - g₃) / 4

theorem residualAverage_rotate (g₀ g₁ g₂ g₃ : ℝ) :
    residualAverage g₁ g₂ g₃ g₀ =
      residualAverage g₀ g₁ g₂ g₃ := by
  unfold residualAverage
  ring

theorem residualOpposite₀_rotate (g₀ g₁ g₂ g₃ : ℝ) :
    residualOpposite₀ g₁ g₃ =
      residualOpposite₁ g₁ g₃ := by
  rfl

theorem residualOpposite₁_rotate (g₀ g₁ g₂ g₃ : ℝ) :
    residualOpposite₁ g₂ g₀ =
      -residualOpposite₀ g₀ g₂ := by
  unfold residualOpposite₁ residualOpposite₀
  ring

theorem residualAlternating_rotate (g₀ g₁ g₂ g₃ : ℝ) :
    residualAlternating g₁ g₂ g₃ g₀ =
      -residualAlternating g₀ g₁ g₂ g₃ := by
  unfold residualAlternating
  ring

theorem residuals_zero_iff (g₀ g₁ g₂ g₃ : ℝ) :
    (residualAverage g₀ g₁ g₂ g₃ = 0 ∧
      residualOpposite₀ g₀ g₂ = 0 ∧
      residualOpposite₁ g₁ g₃ = 0 ∧
      residualAlternating g₀ g₁ g₂ g₃ = 0) ↔
    (g₀ = 0 ∧ g₁ = 0 ∧ g₂ = 0 ∧ g₃ = 0) := by
  unfold residualAverage residualOpposite₀
    residualOpposite₁ residualAlternating
  constructor
  · rintro ⟨ha, hb, hd, he⟩
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    · linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

end SquarePeg


namespace SquarePeg

/-- Terminal linear comparison map in local clockwise coordinates. -/
def localIndexLinear (u v : ℝ) (r : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  (r.2.2.1-r.1,r.2.2.2-r.2.1,
    4*(u*r.1+v*r.2.1),2*(v*r.1-u*r.2.1))

noncomputable def localIndexInverse (u v : ℝ) (s : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let x := (u*(s.2.2.1/4)+v*(s.2.2.2/2))/(u^2+v^2)
  let y := (v*(s.2.2.1/4)-u*(s.2.2.2/2))/(u^2+v^2)
  (x,y,s.1+x,s.2.1+y)

theorem local_index_left_inverse (u v : ℝ) (h : u^2+v^2 ≠ 0)
    (r : ℝ × ℝ × ℝ × ℝ) :
    localIndexInverse u v (localIndexLinear u v r)=r := by
  rcases r with ⟨x,y,z,w⟩
  simp only [localIndexInverse,localIndexLinear,Prod.mk.injEq]
  have hx : (u*(4*(u*x+v*y)/4)+v*(2*(v*x-u*y)/2))/(u^2+v^2)=x := by
    apply (div_eq_iff h).2
    ring
  have hy : (v*(4*(u*x+v*y)/4)-u*(2*(v*x-u*y)/2))/(u^2+v^2)=y := by
    apply (div_eq_iff h).2
    ring
  rw [hx,hy]
  exact ⟨rfl,rfl,by ring,by ring⟩

theorem local_index_right_inverse (u v : ℝ) (h : u^2+v^2 ≠ 0)
    (s : ℝ × ℝ × ℝ × ℝ) :
    localIndexLinear u v (localIndexInverse u v s)=s := by
  rcases s with ⟨m,n,E,O⟩
  simp only [localIndexInverse,localIndexLinear,Prod.mk.injEq]
  refine ⟨by ring,by ring,?_,?_⟩
  · field_simp [h] <;> ring
  · field_simp [h] <;> ring

theorem local_index_linear_continuous :
    Continuous (fun z : ℝ × ℝ × (ℝ × ℝ × ℝ × ℝ) =>
      localIndexLinear z.1 z.2.1 z.2.2) := by
  unfold localIndexLinear
  fun_prop

/-- On the positive horizontal-side chart the comparison matrix can be
deformed to one fixed matrix without ever losing invertibility. -/
def localIndexMatrixPath (u v t : ℝ) (r : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  localIndexLinear ((1-t)*u+t) ((1-t)*v) r

theorem local_index_matrix_path_continuous :
    Continuous (fun z : ℝ × ℝ × ℝ × (ℝ × ℝ × ℝ × ℝ) =>
      localIndexMatrixPath z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold localIndexMatrixPath localIndexLinear
  fun_prop

theorem local_index_matrix_path_zero (u v t : ℝ)
    (r : ℝ × ℝ × ℝ × ℝ)
    (hu : 0 < u) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    localIndexMatrixPath u v t r=(0,0,0,0) ↔ r=(0,0,0,0) := by
  let a := (1-t)*u+t
  let b := (1-t)*v
  have ha : 0 < a := by
    dsimp [a]
    rcases eq_or_lt_of_le ht with hh | hh
    · rw [← hh]
      simpa using hu
    · linarith only [mul_nonneg (sub_nonneg.mpr ht1) hu.le,hh]
  have hn : a^2+b^2 ≠ 0 := by
    have hp := mul_pos ha ha
    nlinarith [sq_nonneg b]
  constructor
  · intro hz
    change localIndexLinear a b r=(0,0,0,0) at hz
    have hh := local_index_left_inverse a b hn r
    rw [hz] at hh
    have hzero : localIndexInverse a b (0,0,0,0)=(0,0,0,0) := by
      simp [localIndexInverse]
    rw [hzero] at hh
    exact hh.symm
  · intro hz
    rw [hz]
    simp [localIndexMatrixPath,localIndexLinear]

theorem local_index_matrix_path_start (u v : ℝ) (r : ℝ × ℝ × ℝ × ℝ) :
    localIndexMatrixPath u v 0 r=localIndexLinear u v r := by
  simp [localIndexMatrixPath]

theorem local_index_matrix_path_end (u v : ℝ) (r : ℝ × ℝ × ℝ × ℝ) :
    localIndexMatrixPath u v 1 r=localIndexLinear 1 0 r := by
  simp [localIndexMatrixPath]

end SquarePeg
