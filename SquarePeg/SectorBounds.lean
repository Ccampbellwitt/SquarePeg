import SquarePeg.SectorAlgebra
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-! Passing the finite sector estimate to the two lower envelopes. -/
namespace SquarePeg.SectorBounds
open Set

def Controls (A B : Set ℝ) (l : ℝ) : Prop :=
  ∀ U ∈ A, ∀ V ∈ B, ∀ z < sInf A, ∃ F a b m : ℝ,
    0 < a ∧ z*a < F ∧ F - U*b ≤ m ∧ F + l*(a+m) ≤ a-b ∧ m+l*(a+m) ≤ V*(b+m)

private def test (U V l z : ℝ) : Prop :=
  ((1-V+l)*z+l)*(1-l*U) ≤ (V+(1-V+l)*U)*(1-l-(1+l)*z)

private theorem below {A B : Set ℝ} {l U V z : ℝ}
    (ua : A ⊆ Icc (0:ℝ) 1) (ub : B ⊆ Icc (0:ℝ) 1)
    (hl : l ∈ Icc (0:ℝ) 1) (h : Controls A B l)
    (hu : U ∈ A) (hv : V ∈ B) (hz : z < sInf A) : test U V l z := by
  obtain ⟨F,a,b,m,ha,hz',hm,hp,hd⟩ := h U hu V hv z hz
  have he := SectorAlgebra.estimate (ua hu) (ub hv) hl ha hm hp hd
  have hza : z ≤ F/a := ((lt_div_iff₀ ha).mpr hz').le
  have hn := add_nonneg (sub_nonneg.mpr (ub hv).2) hl.1
  have hf : 0 ≤ 1-l*U := sub_nonneg.mpr (mul_le_one₀ hl.2 (ua hu).1 (ua hu).2)
  have hg := add_nonneg (ub hv).1 (mul_nonneg hn (ua hu).1)
  exact (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hza hn) l) hf).trans
    (he.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hza (add_nonneg zero_le_one hl.1)) _) hg))

theorem bound {A B : Set ℝ} {l : ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (ua : A ⊆ Icc (0:ℝ) 1) (ub : B ⊆ Icc (0:ℝ) 1)
    (hl : l ∈ Icc (0:ℝ) 1) (h : Controls A B l) :
    SectorAlgebra.Bound (sInf A) (sInf B) l := by
  have hu : sInf A ∈ closure A :=
    csInf_mem_closure ha ⟨0,fun _ hU => (ua hU).1⟩
  have hv : sInf B ∈ closure B :=
    csInf_mem_closure hb ⟨0,fun _ hV => (ub hV).1⟩
  have hz : sInf A ∈ closure (Iio (sInf A)) := by rw [closure_Iio]; exact le_refl (sInf A)
  have he : test (sInf A) (sInf B) l (sInf A) := by
    apply closure_minimal (t := {U | test U (sInf B) l (sInf A)}) _ _ hu
    · intro U hU
      apply closure_minimal (t := {V | test U V l (sInf A)}) _ _ hv
      · intro V hV
        apply closure_minimal (t := {z | test U V l z}) _ _ hz
        · exact fun _ hZ => below ua ub hl h hU hV hZ
        · unfold test
          exact isClosed_le (by fun_prop) (by fun_prop)
      · unfold test
        exact isClosed_le (by fun_prop) (by fun_prop)
    · unfold test
      exact isClosed_le (by fun_prop) (by fun_prop)
  unfold test at he
  unfold SectorAlgebra.Bound
  linear_combination he

end SquarePeg.SectorBounds
