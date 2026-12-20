import SquarePeg.NestedMidpoint

/-! A right projection can meet an opposite acute projection only at a genuine midpoint. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

def Mid (j o : Test) (a : Sectors γ) (K L : Set Plane) :=
  ∃ p ∈ K, ∃ q ∈ L, base j p = base o q ∧ reading j a p = leg o q ∧
    2 * γ (leg j p) = γ (base j p) + γ (reading o a q)

def rightMark (j : Test) (d e : ℝ) (K : Set Plane) (x : K) : ℂ :=
  ⟨e * (base j x.val - d),leg j x.val⟩

theorem rightMark_cont (j : Test) (d e : ℝ) (K : Set Plane) :
    Continuous (rightMark j d e K) :=
  continuous_complex_pair.comp
    ((continuous_const.mul (((base_cont j).comp continuous_subtype_val).sub
      continuous_const)).prodMk ((leg_cont j).comp continuous_subtype_val))

theorem right_avoid (h : Calibrated a) (g : Opposing j o) (ne : e ≠ 0)
    (i : K ⊆ live j γ) (v : L ⊆ live o γ)
    (w : ¬ Mid j o a K L) (x : L) : rightMark o d e L x ∉ range (project j a d e K) := by
  rintro ⟨y,t⟩
  have m : reading j a y.val = leg o x.val := congrArg Complex.im t
  have b : base j y.val = base o x.val :=
    sub_left_inj.mp (mul_left_cancel₀ ne (congrArg Complex.re t :
      e * (base j y.val - d) = e * (base o x.val - d)))
  exact w ⟨_,y.property,_,x.property,b,m,middle h g (i y.property) (v x.property) b m⟩

end SquarePeg.Nested
