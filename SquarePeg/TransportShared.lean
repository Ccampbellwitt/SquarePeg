import SquarePeg.TransportWindows

/-! The same real cut has nonzero relative index for both paths. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {W : I → ℂ} {d : ℝ}

open Encounter

variable {E : Reading} {s : Sectors E.γ} {V : I → ℂ} {S : Set ℂ}

def Active (s : Sectors γ) (W V : I → ℂ) (d z : ℝ) :=
  score s W z ≠ score s W d ∧ score s V z ≠ score s V d

/-- A single test continuum can replace both straight closing segments. -/
theorem choose_cut (b : 0 ≤ s.ρ P) (f : 0 ≤ s.ρ (P*E.R)) (o : E.γ d = 0)
    (cw : Continuous W) (cv : Continuous V) (i : W 0 = P) (j : W 1 = P*E.R)
    (k : V 0 = P) (l : V 1 = P*E.R)
    (c : IsPreconnected S) (m : Complex.I ∈ S) (n : 0 ∈ S) (a : MapsTo (swap E.R) S S)
    (g : Disjoint S (range W)) (h : Disjoint S (range V)) :
    ∃ z ∈ ({E.r,E.c} : Set ℝ), E.γ z ∈ S ∧ Active s W V d z := by
  have e := shift E s b f i j
  rw [symmetric E.unit cw i j c g a m,sub_self,zero_div,add_zero] at e
  have u : E.γ E.r ∈ S := by rw [E.data.atR,← swap_C E.R]; exact a m
  have w : E.γ E.c ∈ S := by rwa [E.data.atC]
  have ne (z) (p : E.γ z ∈ S) (q : score s W z ≠ score s W d) :
      Active s W V d z := by
    refine ⟨q,fun r => q ?_⟩
    have t := same_delta cw cv (i.trans k.symm) (j.trans l.symm) c g h p
      (show E.γ d ∈ S by rwa [o])
    have ted : around W (E.γ z)/(2*π) - around W (E.γ d)/(2*π) =
        around V (E.γ z)/(2*π) - around V (E.γ d)/(2*π) := by rw [← sub_div,t,sub_div]
    simp only [score,i,j,k,l] at r ⊢
    linarith
  by_cases r : score s W E.r = score s W d
  · refine ⟨E.c,by simp,w,ne E.c w ?_⟩
    intro t
    exact E.gap (sub_eq_zero.mp (by rw [← e,r,t,sub_self]))
  exact ⟨E.r,by simp,u,ne E.r u r⟩

end SquarePeg.Transport
