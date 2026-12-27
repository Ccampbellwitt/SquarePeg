import SquarePeg.GridCube
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp

/-! A boundary-preserving homotopy from the identity to a clockwise quarter turn.
Invert the affine blend of the identity with the counterclockwise turn,
then project back into the box coordinatewise. -/

noncomputable section
namespace SquarePeg.RotateBox
open scoped unitInterval

private def denom (s : ℝ) := (1 - s)^2 + s^2

private theorem denom_ne (s : ℝ) : denom s ≠ 0 := by
  unfold denom
  have h : 0 < (1 - s)^2 + s^2 := by nlinarith [sq_nonneg (2*s - 1)]
  exact h.ne'

private def u (s x y : ℝ) := ((1-s)*(x-s) + s*y) / denom s
private def v (s x y : ℝ) := ((1-s)*y - s*(x-s)) / denom s

private def clip : ℝ → I := Set.projIcc 0 1 zero_le_one

def frame (t : I) (p : I × I) : I × I :=
  (clip (u t p.1 p.2), clip (v t p.1 p.2))

theorem continuous_frame : Continuous (Function.uncurry frame) := by
  have hc : Continuous clip := continuous_projIcc
  have hd : Continuous denom := by unfold denom; fun_prop
  have ht : Continuous (fun q : I × I × I => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hden := hd.comp ht
  change Continuous (fun q : I × I × I =>
    (clip (u q.1 q.2.1 q.2.2), clip (v q.1 q.2.1 q.2.2)))
  apply Continuous.prodMk
  · apply hc.comp
    unfold u
    exact Continuous.div (by fun_prop) hden (fun q => denom_ne _)
  · apply hc.comp
    unfold v
    exact Continuous.div (by fun_prop) hden (fun q => denom_ne _)

private theorem clip_val (a : I) : clip a = a := Set.projIcc_val _ a

theorem start (p : I × I) : frame 0 p = p := by
  simp [frame, u, v, denom, clip_val]

theorem finish (p : I × I) : frame 1 p = (p.2, unitInterval.symm p.1) := by
  have hv : v 1 p.1 p.2 = (unitInterval.symm p.1 : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    simp [v, denom]
  have hu : u 1 p.1 p.2 = (p.2 : ℝ) := by simp [u, denom]
  change (clip (u 1 p.1 p.2), clip (v 1 p.1 p.2)) = _
  rw [hu, hv, clip_val, clip_val]

private theorem unclipped {x : ℝ} (h₀ : clip x ≠ 0) (h₁ : clip x ≠ 1) :
    0 < x ∧ x < 1 :=
  ⟨lt_of_not_ge (fun h => h₀ (projIcc_eq_zero.mpr h)),
   lt_of_not_ge (fun h => h₁ (projIcc_eq_one.mpr h))⟩

private theorem mix_pos (t : I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - (t : ℝ))*a + (t : ℝ)*b := by
  rcases t.property.1.eq_or_lt with ht | ht
  · rw [← ht]
    simpa using ha
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le) (mul_pos ht hb)

private theorem mix (t : I) {a b : ℝ} {p : I}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (he : (p : ℝ) = (1 - (t : ℝ))*a + (t : ℝ)*b) : p ≠ 0 ∧ p ≠ 1 := by
  have h₀ : 0 < (p : ℝ) := by rw [he]; exact mix_pos t ha.1 hb.1
  have h₁ : (p : ℝ) < 1 := by
    linarith [mix_pos t (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
  exact ⟨fun h => by subst p; exact lt_irrefl _ h₀,
    fun h => by subst p; exact lt_irrefl _ h₁⟩

theorem interior {t : I} {p : I × I}
    (h : (frame t p).1 ≠ 0 ∧ (frame t p).1 ≠ 1 ∧
      (frame t p).2 ≠ 0 ∧ (frame t p).2 ≠ 1) :
    p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  change clip (u t p.1 p.2) ≠ 0 ∧ clip (u t p.1 p.2) ≠ 1 ∧
    clip (v t p.1 p.2) ≠ 0 ∧ clip (v t p.1 p.2) ≠ 1 at h
  have hu := unclipped h.1 h.2.1
  have hv := unclipped h.2.2.1 h.2.2.2
  have hw : 0 < 1 - v t p.1 p.2 ∧ 1 - v t p.1 p.2 < 1 :=
    ⟨sub_pos.mpr hv.2, sub_lt_self _ hv.1⟩
  have hd := denom_ne t
  have hx := mix t (p := p.1) hu hw (by
    unfold u v
    field_simp [hd]
    unfold denom
    ring)
  refine ⟨hx.1, hx.2, mix t hv hu ?_⟩
  unfold u v
  field_simp [hd]
  unfold denom
  ring

end SquarePeg.RotateBox
end
