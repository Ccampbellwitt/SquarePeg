import SquarePeg.TransportObstruction
import SquarePeg.MirrorArcs

/-! The physical marks on the two old arcs and the exact scale of their images. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval


open Encounter
open scoped ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

theorem plus_seg (γ : ℝ → ℂ) (d b r : ℝ) (z : γ d = 0) (x : I) :
    plus γ d b r x = P * γ (seg b r x) := by
  have e : Path.segment (d,b) (d,r) x = (d,seg b r x) := by
    apply Prod.ext <;> simp [Path.segment_apply,AffineMap.lineMap_apply_module,seg] <;> ring
  simp only [plus,probe,Function.comp_apply,e,prediction,Test.atPair,Test.Z,z,P]
  ring

theorem minus_seg (γ : ℝ → ℂ) (d c s : ℝ) (z : γ (d+1) = 0) (x : I) :
    minus γ d c s x = conj P * γ (seg c s x) := by
  have e : Path.segment (c,d+1) (s,d+1) x = (seg c s x,d+1) := by
    apply Prod.ext <;> simp [Path.segment_apply,AffineMap.lineMap_apply_module,seg] <;> ring
  simp only [minus,probe,Function.comp_apply,e,prediction,Test.atPair,Test.Z,z,P,map_add,
    map_one,Complex.conj_I]
  ring

theorem swap_norm (u : ‖A.R‖ = 1) (x : ℂ) : ‖swap A.R x‖ = ‖x‖ := by
  simp [swap,norm_mul,u]

theorem small_point {y : ℂ} {x : I} {v : I → ℂ}
    (a : v 0 = P) (b : v 1 = P*y) (u : ‖y‖ = 1)
    (h : ‖v x‖ ≤ 1) : x ∈ Ioo (0:I) 1 := by
  have j : 1 < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  refine ⟨lt_of_le_of_ne bot_le ?_,lt_of_le_of_ne le_top ?_⟩
  · rintro rfl
    rw [a,P_norm] at h
    exact not_le.mpr j h
  rintro rfl
  rw [b,norm_mul,u,mul_one,P_norm] at h
  exact not_le.mpr j h

end SquarePeg.Transport
