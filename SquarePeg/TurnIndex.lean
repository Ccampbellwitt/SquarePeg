import SquarePeg.MaskedFlux

/-!
# A discrete angular index carried by the zeros of a complex map

A value records the midpoint defect and a second complex-valued
test. On a fine grid, use the argument increment of the test on a
first edge and the winding of the defect on the opposite face.
All increments and fluxes are measured in turns.
-/

noncomputable section
namespace SquarePeg.TurnIndex
open Real Grid Finset
open scoped unitInterval

abbrev Value := ℂ × ℂ
abbrev Hyper := I × Cube

def step (a b : Value) : ℝ :=
  if a.2 = 0 ∨ b.2 = 0 then 0 else delta a.2 b.2 / (2*π)

def flux (a b c d : Value) : ℝ :=
  faceChange a.1 b.1 c.1 d.1 / (2*π)

/-- In the order a,b,c,d,e,f,g,h the three coordinates are
bits 1, 2 and 4, respectively, starting at the origin. -/
def form (S : Value → Value → ℝ) (a b c d e f g h : Value) : ℝ :=
  S a b * flux b d f h - S a c * flux c d g h + S a e * flux e f g h

def sample (G : Cube → Value) (n i j k : ℕ) : Value := G (point n i j k)

def entry (S : Value → Value → ℝ) (G : Cube → Value) (n i j k : ℕ) : ℝ :=
  let g := sample G n
  form S (g i j k) (g (i+1) j k) (g i (j+1) k) (g (i+1) (j+1) k)
    (g i j (k+1)) (g (i+1) j (k+1)) (g i (j+1) (k+1)) (g (i+1) (j+1) (k+1))

def total (S : Value → Value → ℝ) (G : Cube → Value) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, entry S G n i j k

def index (G : Cube → Value) (n : ℕ) := total step G n

def weight (L : Value → ℝ) (G : Cube → Value) (n : ℕ) (t : I) : ℝ :=
  ∑ j ∈ range n, ∑ k ∈ range n, L (G (t,node n j,node n k)) *
    flux (G (t,node n j,node n k)) (G (t,node n (j+1),node n k))
      (G (t,node n j,node n (k+1))) (G (t,node n (j+1),node n (k+1)))

def Safe (G : Cube → Value) : Prop :=
  ∀ x, (G x).1 = 0 → (G x).2 ≠ 0 ∧
    x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1

def slice (H : Hyper → Value) (t : I) : Cube → Value := fun x => H (t,x)
def wall (H : Hyper → Value) (t : I) : Cube → Value := fun x => H (x.1,t,x.2)

end SquarePeg.TurnIndex
end
