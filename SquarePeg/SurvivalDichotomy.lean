import SquarePeg.SubsequenceExtraction
import SquarePeg.CollapseDiagnostics
import SquarePeg.SideLength
import Mathlib

/-!
# Survival-or-collapse dichotomy for bounded square parameters

Compactness gives a convergent subsequence. Its limiting side vector
is either nonzero (a genuine square configuration) or zero (all four
corners coalesce). This does not prove that the first alternative occurs
on arbitrary Jordan curves.
-/

namespace SquarePeg

/-- Every bounded sequence of square parameters has a subsequence whose
limit is either nondegenerate or has all four corners at its base point. -/
theorem parameterBox_survival_or_collapse
    (s : ℕ → Parameters) (A B U V : ℝ)
    (hbox : ∀ n, s n ∈ parameterBox A B U V) :
    ∃ p ∈ parameterBox A B U V,
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Filter.Tendsto (s ∘ k) Filter.atTop (nhds p) ∧
        ((p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) ∨
          (p.2.1 = 0 ∧ p.2.2 = 0 ∧
            corner0 p = p.1 ∧ corner1 p = p.1 ∧
            corner2 p = p.1 ∧ corner3 p = p.1)) := by
  obtain ⟨p, hp, k, hk, hlim⟩ :=
    parameterBox_subsequence s A B U V hbox
  refine ⟨p, hp, k, hk, hlim, ?_⟩
  by_cases hzero : p.2.1 = 0 ∧ p.2.2 = 0
  · right
    rcases p with ⟨⟨a, b⟩, ⟨u, v⟩⟩
    obtain ⟨rfl, rfl⟩ := hzero
    simpa using (show
      (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧
        corner0 ((a, b), (0, 0)) = (a, b) ∧
        corner1 ((a, b), (0, 0)) = (a, b) ∧
        corner2 ((a, b), (0, 0)) = (a, b) ∧
        corner3 ((a, b), (0, 0)) = (a, b) from by
          simp [corners_at_zero_side])
  · left
    exact not_and_or.mp hzero

/-- The collapse branch additionally forces all four corner sequences
of the extracted subsequence to converge to the same base point. -/
theorem parameterBox_survival_or_coalescence
    (s : ℕ → Parameters) (A B U V : ℝ)
    (hbox : ∀ n, s n ∈ parameterBox A B U V) :
    ∃ p ∈ parameterBox A B U V,
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Filter.Tendsto (s ∘ k) Filter.atTop (nhds p) ∧
        ((p.2.1 ≠ 0 ∨ p.2.2 ≠ 0) ∨
          (p.2.1 = 0 ∧ p.2.2 = 0 ∧
            ∀ i : Fin 4, Filter.Tendsto
              (fun n => if i.val = 0 then corner0 (s (k n))
                else if i.val = 1 then corner1 (s (k n))
                else if i.val = 2 then corner2 (s (k n))
                else corner3 (s (k n)))
              Filter.atTop (nhds p.1))) := by
  obtain ⟨p, hp, k, hk, hlim, hcases⟩ :=
    parameterBox_survival_or_collapse s A B U V hbox
  refine ⟨p, hp, k, hk, hlim, ?_⟩
  rcases hcases with hsurvive | hcollapse
  · exact Or.inl hsurvive
  · right
    rcases hcollapse with ⟨hu, hv, _⟩
    refine ⟨hu, hv, ?_⟩
    rcases p with ⟨⟨a, b⟩, ⟨u, v⟩⟩
    dsimp at hu hv
    subst u
    subst v
    exact all_corners_coalesce_at_zero_side (s ∘ k) a b hlim

end SquarePeg
