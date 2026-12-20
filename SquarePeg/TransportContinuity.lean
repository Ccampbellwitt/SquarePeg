import SquarePeg.MirrorReading

/-! The endpoint directions fix the difference of two angular increments. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real Mirror AlignedIncidence
open scoped unitInterval

variable {W : I → ℂ}

open Encounter Exchange
open scoped ComplexConjugate

theorem same_shift {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (a : Continuous f) (b : Continuous g)
    (e : ∀ x, Circle.exp (f x) = Circle.exp (g x)) (u v : X) :
    f u - g u = f v - g v := by
  have eq : (fun x => f x - g x) = fun _ => f v - g v := by
    apply (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
      isLocalHomeomorph_circleExp.isLocallyInjective (a.sub b) continuous_const _ v rfl
    funext x
    simp [Circle.exp_sub,e]
  exact congrFun eq u

theorem move {X : Type*} [TopologicalSpace X] {v : X → ℂ}
    (c : Continuous W) (p : Continuous v) (h : ∀ x, v x ∉ range W) :
    Continuous fun x => around W (v x) :=
  change_cont (f := fun t : X × I => W t.2 - v t.1)
    ((c.comp continuous_snd).sub (p.comp continuous_fst))
    (fun t => sub_ne_zero.mpr fun e => h t.1 ⟨t.2,e⟩)

theorem cross_bearing {X R : ℂ} (h : Off R X) :
    bearing (cross P (P*R) X) = bearing (P-X) / bearing (P*R-X) := by
  have t : cross P (P*R) X = (P-X) * conj (P*R-X) := by
    rw [cross,← neg_sub X P,← neg_sub X (P*R),map_neg,neg_mul_neg]
  have p := sub_ne_zero.mpr h.1.symm
  have q := sub_ne_zero.mpr h.2.symm
  rw [t,bearing_mul p ((map_ne_zero _).mpr q),bearing_conj q,div_eq_mul_inv]

theorem from_spin {X R : ℂ} {u : ℝ} (h : Off R X) (s : Spin (cross P (P*R) X) u) :
    Circle.exp (2*π*u) = bearing (P-X) / bearing (P*R-X) := by
  rw [← cross_bearing h]
  have p : cross P (P*R) X ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h.1) ((map_ne_zero _).mpr (sub_ne_zero.mpr h.2))
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr p))
    (s.trans (radial _).symm))

end SquarePeg.Transport
