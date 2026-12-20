import SquarePeg.TransportParents

/-! A common direct frame and one real lift for both parent triples. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {d : ℝ}

open Encounter Exchange

def plus (γ : ℝ → ℂ) (d b r : ℝ) := probe Test.F γ (d,b) (d,r)
def minus (γ : ℝ → ℂ) (d c s : ℝ) := probe Test.E γ (c,d+1) (s,d+1)

def joint (a : Sectors γ) (b r c s d z : ℝ) :=
  Together Test.F Test.E a (d,b) (d,r) (c,d+1) (s,d+1) d z

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

structure UnitPair (A : Reading) (k : Sectors A.γ) (b s d : ℝ) (T : Set Triple) : Prop where
  calibrated : Calibrated k
  parents : Parents k T
  left : (b,A.c,d) ∈ T
  right : (A.r,s,d) ∈ T
  origin : A.γ d = 0
  one : A.γ b = 1
  br : b < A.r
  cs : A.c < s

namespace UnitPair
variable (u : UnitPair A k b s d T)
include u

theorem axes : d < b ∧ A.r < A.c ∧ s < d+1 :=
  ⟨(u.parents.2 _ u.left).1.1,A.data.rc,(u.parents.2 _ u.right).1.2.2⟩

theorem last_mark : A.γ s = Complex.I * A.R := by
  have e := (u.parents.2 _ u.right).2.1
  simpa only [u.origin,A.data.atR,sub_zero] using e

theorem start_plus : plus A.γ d b A.r 0 = P := by
  simp [plus,probe,prediction,Test.atPair,Test.Z,u.origin,u.one,P]

theorem finish_plus : plus A.γ d b A.r 1 = P*A.R := by
  simp [plus,probe,prediction,Test.atPair,Test.Z,u.origin,A.data.atR,P]
  ring

theorem start_minus : minus A.γ d A.c s 0 = P := by
  simp [minus,probe,prediction,Test.atPair,Test.Z,u.origin,u.calibrated.periodic _,A.data.atC,P]
  ring

theorem finish_minus : minus A.γ d A.c s 1 = P*A.R := by
  simp [minus,probe,prediction,Test.atPair,Test.Z,u.origin,u.calibrated.periodic _,u.last_mark,P]
  linear_combination -A.R * Complex.I_mul_I

theorem interior : 0 < k.ρ P ∧ 0 < k.ρ (P*A.R) := by
  have w := (u.parents.both u.calibrated u.left u.right).1
  exact ⟨by rw [← u.start_plus]; exact w.initial,by rw [← u.finish_plus]; exact w.final⟩

end UnitPair

end SquarePeg.Transport
