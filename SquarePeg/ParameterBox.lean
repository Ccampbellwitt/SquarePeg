import SquarePeg.CollapseDiagnostics
import Mathlib

/-!
# Compact square-parameter regions

A uniform coordinate bound on the base point and side vector places square
parameters in a compact box. This is a useful extraction domain, but does
not assert that arbitrary approximating squares admit a nonzero side limit.
-/

namespace SquarePeg

/-- A bounded closed box for square parameters, with independent coordinate
bounds for base and side vector. -/
def parameterBox (A B U V : ℝ) : Set Parameters :=
  (Set.Icc (-A) A ×ˢ Set.Icc (-B) B) ×ˢ
    (Set.Icc (-U) U ×ˢ Set.Icc (-V) V)

/-- The box is compact, whether or not it is nonempty. -/
theorem isCompact_parameterBox (A B U V : ℝ) :
    IsCompact (parameterBox A B U V) := by
  unfold parameterBox
  exact (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)

/-- A square with coordinates bounded in absolute value belongs to the
corresponding compact parameter box. -/
theorem mem_parameterBox_of_abs_le
    (p : Parameters) (A B U V : ℝ)
    (ha : |p.1.1| ≤ A) (hb : |p.1.2| ≤ B)
    (hu : |p.2.1| ≤ U) (hv : |p.2.2| ≤ V) :
    p ∈ parameterBox A B U V := by
  simp only [parameterBox, Set.mem_prod, Set.mem_Icc]
  constructor
  · constructor
    · exact ⟨(abs_le.mp ha).1, (abs_le.mp ha).2⟩
    · exact ⟨(abs_le.mp hb).1, (abs_le.mp hb).2⟩
  · constructor
    · exact ⟨(abs_le.mp hu).1, (abs_le.mp hu).2⟩
    · exact ⟨(abs_le.mp hv).1, (abs_le.mp hv).2⟩

end SquarePeg
