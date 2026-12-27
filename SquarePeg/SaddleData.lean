import Mathlib.Topology.Algebra.Ring.Real

/-! # The transverse equations in a two-graph chart -/

noncomputable section
namespace SquarePeg.Saddle

/-- Each nontrivial secant has absolute slope strictly below one. -/
def Strict (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≠ y → |f x - f y| < |x - y|

/-- The heights are `u` and `-v`. No uniform slope gap is required. -/
structure Data (u v : ℝ → ℝ) : Prop where
  cu : Continuous u
  cv : Continuous v
  su : Strict u
  sv : Strict v
  u0 : u 0 = 0
  v0 : v 0 = 0

def a (z p q : ℝ) := z + (p - q) / 2
def b (z p q : ℝ) := z - (p + q) / 2
def c (z p q : ℝ) := z + (p + q) / 2
def d (z p q : ℝ) := z - (p - q) / 2

def J (u v : ℝ → ℝ) (z p q : ℝ) : ℝ :=
  u (a z p q) - u (b z p q) + v (c z p q) - v (d z p q)

/-- Vanishing of the two transverse partial derivatives of the action. -/
def Critical (u v : ℝ → ℝ) (z p q : ℝ) : Prop :=
  p = (u (a z p q) + u (b z p q) + v (c z p q) + v (d z p q)) / 2 ∧
  q = (u (a z p q) - u (b z p q) - v (c z p q) + v (d z p q)) / 2

def NoSquare (u v : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ z p q : ℝ, 0 < z → z < T → Critical u v z p q → J u v z p q ≠ 0

end SquarePeg.Saddle
end
