import SquarePeg.NestedHalf
import SquarePeg.TransportSigned

/-! Both recuts inherit the very same choice of a connected half of the parents. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

def pivot (t : Triple) := t.2.2

def Only (T : Set Triple) (b r c s d : ℝ) :=
  ∀ t ∈ T, pivot t = d → t = (b,c,d) ∨ t = (r,s,d)

def Leaning (j : Test) (S : Set Plane) (d e : ℝ) :=
  S ⊆ half (base j) d e

theorem common (u : UnitPair A k b s d T) (w : Only T b A.r A.c s d) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∃ Q ⊆ T, UnitPair A k b s d Q ∧ Q ⊆ half pivot d e ∧
      Leaning Test.F (upper '' Q) d e ∧ Leaning Test.E (lower '' Q) d e := by
  have c : Continuous pivot := continuous_snd.comp continuous_snd
  obtain ⟨g,r,i⟩ := half_connected u.parents.1 c w u.left u.right rfl rfl
  let Q := T ∩ half pivot d g
  refine ⟨g,r,Q,inter_subset_left,
    ⟨u.calibrated,⟨i,fun x h => u.parents.2 x h.1⟩,
      ⟨u.left,by simp [half,pivot]⟩,⟨u.right,by simp [half,pivot]⟩,
      u.origin,u.one,u.br,u.cs⟩,inter_subset_right,?_,?_⟩
  · rintro _ ⟨t,h,rfl⟩
    simpa [half,base,Test.sign,upper,pivot,show (-1:ℝ) ≠ 1 by norm_num] using h.2
  rintro _ ⟨t,h,rfl⟩
  simpa [half,base,Test.sign,lower,pivot] using h.2

end SquarePeg.Nested
