import SquarePeg.JumpBearing
import SquarePeg.HullChart
import SquarePeg.JumpSpan

/-!
# Compatible argument lifts on the two sides of the curve

The real gap comes from swapping the two actual marks in the
exterior chart. A sector jump depends on which end of the ordered
chord is the anchor and on the sign of the eighth turn.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Real AlignedIncidence

variable {γ : ℝ → ℂ}

def gap (k : Hull.Chart γ) (X Y : ℂ) := k.χ X Y - k.χ Y X + 1/2

structure Sectors (γ : ℝ → ℂ) where
  k : Hull.Chart γ
  ρ : ℂ → ℝ
  ψ : ℂ → ℂ → ℝ
  cr : Continuous ρ
  outside : ∀ Z, ρ Z ≤ 0 → Z ∈ k.ext
  boundary : ∀ Z, ρ Z = 0 ↔ Z ∈ range γ
  alpha : InjOn k.α (range γ)
  positive : ∀ X ∈ range γ, ∀ Y ∈ range γ, X ≠ Y → gap k X Y ∈ Ioo 0 1
  cont : ContinuousOn (Function.uncurry ψ)
    {u | u.1 ∈ range γ ∧ 0 ≤ ρ u.2 ∧ u.1 ≠ u.2}
  lift : ∀ X ∈ range γ, ∀ Z, 0 ≤ ρ Z → X ≠ Z →
    Circle.exp (2*π*ψ X Z) = bearing (Z-X) / k.α X
  agree : ∀ X ∈ range γ, ∀ Y ∈ range γ, X ≠ Y → ψ X Y = k.χ X Y

variable {X Y Z : ℂ} {σ : ℝ}

/-- X is the anchor, Y the other mark and Z the predicted point.
σ is +1 for E anchored at V and −1 for F or G anchored at U. -/
structure Shot (γ : ℝ → ℂ) (σ : ℝ) (X Y Z : ℂ) : Prop where
  atX : X ∈ range γ
  atY : Y ∈ range γ
  xy : X ≠ Y
  zx : Z ≠ X
  zy : Z ≠ Y
  sign : σ = 1 ∨ σ = -1
  bearing_eq : bearing (Z-X) / bearing (Y-X) = Circle.exp (2*π*(-σ/8))

namespace Shot
variable {U V : ℂ}

theorem E (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : U ≠ V) :
    Shot γ 1 V U (U+Complex.I*(V-U)) :=
  ⟨hv,hu,ne.symm,(E_ne ne rfl).2,(E_ne ne rfl).1,.inl rfl,bearing_E ne rfl⟩

theorem F (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : U ≠ V) :
    Shot γ (-1) U V (V+Complex.I*(V-U)) :=
  ⟨hu,hv,ne,(F_ne ne rfl).1,(F_ne ne rfl).2,.inr rfl,by simpa using bearing_F ne rfl⟩

theorem G (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : U ≠ V) :
    Shot γ (-1) U V (U+(1+Complex.I)*(V-U)/2) :=
  ⟨hu,hv,ne,(G_ne ne rfl).1,(G_ne ne rfl).2,.inr rfl,by simpa using bearing_G ne rfl⟩

theorem GV (hu : U ∈ range γ) (hv : V ∈ range γ) (ne : U ≠ V) :
    Shot γ 1 V U (U+(1+Complex.I)*(V-U)/2) :=
  ⟨hv,hu,ne.symm,(G_ne ne rfl).2,(G_ne ne rfl).1,.inl rfl,bearing_GV ne rfl⟩
end Shot

namespace Sectors
variable (a : Sectors γ)

def exterior (σ : ℝ) (X Y Z : ℂ) := σ*(a.k.χ Z X - a.k.χ Y X)+1/8
def interior (σ : ℝ) (X Y Z : ℂ) := σ*(a.ψ X Z - a.k.χ X Y)+1/8

theorem on_curve (h : X ∈ range γ) : X ∈ a.k.ext := by
  obtain ⟨x,rfl⟩ := h
  exact a.k.boundary _

theorem chart (h : X ∈ a.k.ext) (j : Y ∈ range γ) (ne : X ≠ Y) :
    Circle.exp (2*π*a.k.χ X Y) = bearing (Y-X) / a.k.α X := by
  obtain ⟨y,rfl⟩ := j
  exact a.k.lift _ h _ ne

theorem integral (h : Shot γ σ X Y Z) (hz : 0 ≤ a.ρ Z) :
    ∃ j : ℤ, a.interior σ X Y Z = j := by
  have eq : Circle.exp (2*π*((a.ψ X Z-a.k.χ X Y)-(-σ/8))) = 1 := by
    rw [mul_sub,mul_sub,Circle.exp_sub,Circle.exp_sub,a.lift _ h.atX _ hz h.zx.symm,
      a.chart (a.on_curve h.atX) h.atY h.xy,div_div_div_cancel_right,h.bearing_eq,div_self']
  obtain ⟨j,he⟩ := Circle.exp_eq_one.mp eq
  have e : (a.ψ X Z-a.k.χ X Y)-(-σ/8) = j := by
    apply mul_left_cancel₀ (by positivity : 2*π ≠ 0)
    linarith
  unfold interior
  rcases h.sign with e'|e' <;> rw [e'] at e ⊢
  · exact ⟨j,by linarith⟩
  exact ⟨-j,by push_cast; linarith⟩

theorem diff (h : Shot γ σ X Y Z) (hz : a.ρ Z = 0) :
    a.exterior σ X Y Z - a.interior σ X Y Z =
      σ*(gap a.k X Y-gap a.k X Z) := by
  unfold exterior interior gap
  rw [a.agree _ h.atX _ ((a.boundary Z).mp hz) h.zx.symm]
  ring

theorem flip {z : ℂ} (nz : z ≠ 0) :
    (bearing (-z) : ℂ) = -(bearing z : ℂ) := by
  have rad (u : ℂ) : (‖u‖ : ℂ)*(bearing u : ℂ) = u := Complex.norm_mul_exp_arg_mul_I _
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))
  rw [mul_neg,rad]
  simpa only [norm_neg] using rad (-z)

theorem gap_exp (hx : X ∈ range γ) (hy : Y ∈ range γ) (ne : X ≠ Y) :
    Circle.exp (2*π*gap a.k X Y) = a.k.α Y / a.k.α X := by
  have e : bearing (X-Y) = Circle.exp π * bearing (Y-X) := by
    apply Circle.ext
    rw [← neg_sub Y X,flip (sub_ne_zero.mpr ne.symm),Circle.coe_mul,Circle.coe_exp,
      Complex.exp_pi_mul_I,neg_one_mul]
  rw [gap,mul_add,mul_sub,Circle.exp_add,Circle.exp_sub,
    a.chart (a.on_curve hx) hy ne,a.chart (a.on_curve hy) hx ne.symm,
    e,show 2*π*(1/2) = π by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  calc
    _ = (bearing (Y-X) * (bearing (Y-X))⁻¹)*((Circle.exp π)⁻¹*Circle.exp π)*(a.k.α Y*(a.k.α X)⁻¹) := by
      simp only [mul_assoc,mul_left_comm,mul_comm]
    _ = _ := by simp

theorem apart (h : Shot γ σ X Y Z) (hz : a.ρ Z = 0) :
    a.exterior σ X Y Z - a.interior σ X Y Z ≠ 0 := by
  rw [a.diff h hz]
  apply mul_ne_zero (by rcases h.sign with e|e <;> rw [e] <;> norm_num)
  apply sub_ne_zero.mpr
  intro e
  have z := (a.boundary Z).mp hz
  have eq := a.gap_exp h.atX h.atY h.xy
  rw [e,a.gap_exp h.atX z h.zx.symm] at eq
  exact h.zy (a.alpha z h.atY (div_left_injective eq))

end Sectors
end SquarePeg.SidePasting
