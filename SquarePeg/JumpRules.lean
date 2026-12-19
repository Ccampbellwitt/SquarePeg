import SquarePeg.JumpParam
import SquarePeg.ProtectedMidpoint

/-! The four choices for a predicted contact, including both readings
of the left diagonal point. Each choice carries its actual companion. -/
noncomputable section
namespace SquarePeg.SidePasting
open Set Exchange
open Complex (I)

inductive Test where
  | E | F | G | GV

namespace Test
variable (j : Test) {U V : ℂ} {γ : ℝ → ℂ} {a : Sectors γ}

def sign : ℝ := match j with
  | E | GV => 1
  | F | G => -1

def X (U V : ℂ) := match j with
  | E | GV => V
  | F | G => U

def Y (U V : ℂ) := match j with
  | E | GV => U
  | F | G => V

def Z (U V : ℂ) := match j with
  | E => U+I*(V-U)
  | F => V+I*(V-U)
  | G | GV => U+(1+I)*(V-U)/2

def W (U V : ℂ) := match j with
  | E => V+I*(V-U)
  | F => U+I*(V-U)
  | G | GV => U+(1-I)*(V-U)/2

theorem shot (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : U ≠ V) :
    Shot γ j.sign (j.X U V) (j.Y U V) (j.Z U V) := by
  cases j
  · exact Shot.E hu hv ne
  · exact Shot.F hu hv ne
  · exact Shot.G hu hv ne
  · exact Shot.GV hu hv ne

private theorem side (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : U ≠ V)
    (he : U+I*(V-U) ∈ range γ) (hf : V+I*(V-U) ∈ range γ) :
    HasCenteredSquare (range γ) := by
  refine square_of_centered_diagonals hu hv hf he
    (sub_ne_zero.mpr (F_ne ne rfl).1) ?_ (by ring)
  rw [mul_sub _ (V+_),mul_add _ V,← mul_assoc I I,Complex.I_mul_I]
  ring

private theorem diagonal (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : U ≠ V)
    (hg : U+(1+I)*(V-U)/2 ∈ range γ) (hh : U+(1-I)*(V-U)/2 ∈ range γ) :
    HasCenteredSquare (range γ) :=
  square_of_centered_diagonals hu hh hv hg (sub_ne_zero.mpr ne.symm) (by ring) (by ring)

theorem square (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : U ≠ V)
    (hz : j.Z U V ∈ range γ) (hw : j.W U V ∈ range γ) : HasCenteredSquare (range γ) := by
  cases j
  · exact side hu hv ne hz hw
  · exact side hu hv ne hw hz
  · exact diagonal hu hv ne hz hw
  · exact diagonal hu hv ne hz hw

private theorem bound (u : ℂ) (h : ‖u‖ ≤ 2) (z : ℂ) : ‖u*z/2‖ ≤ ‖z‖ := by
  rw [norm_div,norm_mul,Complex.norm_ofNat,div_le_iff₀ (by norm_num),mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem distance (U V : ℂ) : dist (j.Y U V) (j.Z U V) ≤ dist U V := by
  rw [dist_comm,dist_eq_norm_sub,dist_comm U V,dist_eq_norm_sub]
  cases j <;> simp only [Y,Z,add_sub_cancel_left]
  · simp
  · simp
  · rw [show U+(1+I)*(V-U)/2-V = (I-1)*(V-U)/2 by ring]
    apply bound
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  · apply bound
    exact (norm_add_le _ _).trans (by simp; norm_num)

theorem short (h : Calibrated a) {p : Plane} {δ : ℝ} (d : δ ≤ 1) (hp : p ∈ band δ) :
    a.short j.sign δ (j.X (γ p.1) (γ p.2)) (j.Y (γ p.1) (γ p.2)) := by
  have f := h.forward hp.1 (hp.2.trans_le d)
  have r := h.reverse hp.1 (hp.2.trans_le d)
  cases j <;> norm_num [Sectors.short,sign,X,Y,f,r,hp.2]

theorem continuous (c : Continuous γ) :
    Continuous (fun p : Plane => j.X (γ p.1) (γ p.2)) ∧
    Continuous (fun p : Plane => j.Y (γ p.1) (γ p.2)) ∧
    Continuous (fun p : Plane => j.Z (γ p.1) (γ p.2)) ∧
    Continuous (fun p : Plane => j.W (γ p.1) (γ p.2)) := by
  cases j <;> simp only [X,Y,Z,W] <;> refine ⟨?_,?_,?_,?_⟩ <;> fun_prop

end Test
end SquarePeg.SidePasting
