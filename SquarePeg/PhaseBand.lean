import SquarePeg.RootProjection

/-! # Phase sweeps at a fixed scale

X can be a continuum of pairs of ordered diagonals. The interval is
the interpolation variable. The scale can vary along each interpolation,
provided it is bracketed at two fixed pairs for every fraction.
-/

namespace SquarePeg.Exchange

open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]

/-- A single compact connected subset at the chosen scale meets both
ends of the interpolation and realizes every intermediate phase.
No path in the space of pairs is assumed. -/
theorem level_phase_sweep (scale θ : I × X → ℝ) (hs : Continuous scale)
    (hθ : Continuous θ) (c d : X) (r α β : ℝ)
    (lo : ∀ t, scale (t,c) < r) (hi : ∀ t, r < scale (t,d))
    (left : ∀ x, θ (0,x) ≤ α) (right : ∀ x, β ≤ θ (1,x)) :
    ∃ S : Set (I × X), IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, scale p = r) ∧ (∀ t, ∃ x, (t,x) ∈ S) ∧ Icc α β ⊆ θ '' S := by
  obtain ⟨S,hc,conn,eq,hit⟩ := continuum_projection (fun p => scale p - r)
    (hs.sub continuous_const) c d (fun t => sub_neg.mpr (lo t)) (fun t => sub_pos.mpr (hi t))
  refine ⟨S,hc,conn,fun p hp => sub_eq_zero.mp (eq p hp),hit,?_⟩
  obtain ⟨x,hx⟩ := hit 0
  obtain ⟨y,hy⟩ := hit 1
  exact (Icc_subset_Icc (left x) (right y)).trans
    (conn.isPreconnected.intermediate_value hx hy hθ.continuousOn)

/-- In polar coordinates, the same bracketing pairs give a whole
sector of residual values, at all radii between the two bounds.
The angle is a continuous real lift and may span several turns. -/
theorem polar_band (F : I × X → ℂ) (θ : I × X → ℝ) (hf : Continuous F)
    (hθ : Continuous θ) (polar : ∀ p, F p = ‖F p‖ * Complex.exp (θ p * Complex.I))
    (c d : X) (a b α β : ℝ) (lo : ∀ t, ‖F (t,c)‖ ≤ a) (hi : ∀ t, b ≤ ‖F (t,d)‖)
    (left : ∀ x, θ (0,x) ≤ α) (right : ∀ x, β ≤ θ (1,x)) :
    ∀ r ∈ Ioo a b, ∀ u ∈ Icc α β, (r : ℂ) * Complex.exp (u * Complex.I) ∈ range F := by
  intro r hr u hu
  obtain ⟨S,_,_,eq,_,hit⟩ := level_phase_sweep (fun p => ‖F p‖) θ hf.norm hθ c d r α β
    (fun t => (lo t).trans_lt hr.1) (fun t => hr.2.trans_le (hi t)) left right
  obtain ⟨p,hp,he⟩ := hit hu
  exact ⟨p,by rw [polar p,eq p hp,he]⟩

end SquarePeg.Exchange
