import SquarePeg.NestedInherit

/-! Either a genuine midpoint or two strict simultaneous comparisons at every inner child. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {j o : Test} {K L : Set Plane} {p q : Plane} {b r c s l u : ℝ}

def Strict (j o : Test) (a : Sectors γ) (K L : Set Plane) (d e : ℝ) :=
  Before j o a K L d ∧ ∃ S : Set (Choices K L), Projects S ∧ ∀ w ∈ S,
    Quad a j o e w.1.val w.2.1.val w.2.2.1.val w.2.2.2.val ∧
    Earlier j o a w.1.val w.2.2.1.val ∧ Earlier j o a w.1.val w.2.2.2.val

theorem strict_or_mid (h : Calibrated a) (g : Opposing j o) (ne : e ≠ 0)
    (i : Protected j a K) (v : Protected o a L)
    (s : Shields (project j a d e K) (project o a d e L))
    (pivot : ∃ p ∈ K, base j p = d ∧ ∀ q ∈ L, base o q = d → Earlier j o a p q) :
    Strict j o a K L d e ∨ Mid j o a K L := by
  by_cases n : Mid j o a K L
  · exact .inr n
  have b := all_wall h g ne i v s n pivot
  obtain ⟨p,t,w,_⟩ := pivot
  obtain ⟨S,pr,x⟩ := all_matches i v s ne
  have r := persist h i v pr g n b ⟨p,t,w⟩
  have l := r (fun w => w.2.2.1) (by fun_prop) (fun y t => (x y t).match_low)
  have u := r (fun w => w.2.2.2) (by fun_prop) (fun y t => (x y t).match_high)
  exact .inl ⟨b,S,pr,fun y t => ⟨x y t,l y t,u y t⟩⟩

def Outcome (a : Sectors γ) (K L : Set Plane) (d e : ℝ) :=
  (All a Test.F Test.E e K L ∧
    (Strict Test.F Test.E a K L d e ∨ Mid Test.F Test.E a K L)) ∨
  (All a Test.E Test.F e L K ∧
    (Strict Test.E Test.F a L K d e ∨ Mid Test.E Test.F a L K))

end SquarePeg.Nested
