import SquarePeg.NodeGate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# Two obstructions for the angular allocation

All areas and angular masses in the examples are in units of the
ordinary meridian integral. The examples concern the height inequalities
only. The projected diagram and its meridian data are inputs.
-/
noncomputable section
namespace SquarePeg.PegScale.NodeGate

variable {C M : Type*} [LinearOrder M]

theorem gap_bound (D : Diagram C M) {Q : ℝ} {P : M → ℝ}
    (hQ : 0 ≤ Q) (m : Mass Q P) (i : C) :
    D.gap Q P i ≤ D.offset i + Q := by
  have u := m (D.lower i) (D.upper i)
  unfold Diagram.gap jump at *
  split_ifs at * <;> first | linarith | order

theorem blocked_pocket (D : Diagram C M) {Q B : ℝ} (i : C) (hQ : 0 ≤ Q)
    (hB : 0 < B) (c : D.offset i = -B + 2 - 2*(2+Q)) :
    ¬ ∃ P, Mass Q P ∧ ∀ j, 0 < D.gap Q P j := by
  rintro ⟨P,m,g⟩
  linarith [gap_bound D hQ m i, g i]

/-- Use names to record the five rows in their cyclic order of first
occurrence. -/
inductive Mark
  | first | second | third | fourth | fifth
  deriving Fintype

open Mark

def five (Q A D E F G : ℝ) : Diagram Mark ℕ where
  lower := fun i => match i with
    | first => 1 | second => 2 | third => 9 | fourth => 5 | fifth => 7
  upper := fun i => match i with
    | first => 0 | second => 3 | third => 4 | fourth => 6 | fifth => 8
  offset := fun i => match i with
    | first => A - 1 - Q
    | second => -D
    | third => 2 - E - 2*F - 2*G
    | fourth => F - 2 - Q
    | fifth => G - 2 - Q

theorem linked (Q A D E F G : ℝ) (e : ℝ) :
    (five Q A D E F G).edge Q e third fourth +
    (five Q A D E F G).edge Q e fourth third = -E-F-2*G-2*e := by
  norm_num [five,Diagram.edge,Diagram.cost,jump]
  ring

theorem linked_failure {Q A D E F G : ℝ} (hQ : 0 ≤ Q)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G) :
    ¬ ∃ P, Mass Q P ∧ ∀ i, 0 < (five Q A D E F G).gap Q P i := by
  intro h
  obtain ⟨e,p,k⟩ := ((five Q A D E F G).strict_iff first hQ).mp h
  have c := two_step k third fourth
  rw [linked] at c
  linarith

theorem separate_pass (i : Mark) :
    0 < (five 12 5 1 1 3 3).edge 12 0 i i := by
  cases i <;> norm_num [five,Diagram.edge,Diagram.cost,jump]

end SquarePeg.PegScale.NodeGate
