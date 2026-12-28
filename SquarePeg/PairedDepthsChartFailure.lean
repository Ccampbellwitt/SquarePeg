import SquarePeg.PairedDepthsChartBase

/-! # Reading failed shortenings in physical coordinates -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftChart
open Lattice Set

variable {f g F G : ℝ → ℝ} {T : ℝ} {P : ShiftChart}

private theorem mass {x : Vec} (v : P.action F G T x ≤ 0) :
    jointMass F G (P.left T x) (P.right T x) (terrainH T x) ≤
      (terrainH T x ^ 2 - (P.right T x - P.left T x)^2)/2 := by
  rw [diff]
  unfold action at v
  linarith only [v]

theorem failed (hf : InCone f) (hg : InCone g)
    (v : P.Valid T) (h : Failed (P.action F G T) (P.gradient f g T)) :
    ∃ s t h u, NonnegativeInner f g (s,t,h) ∧ |t-s| < T ∧
      t = T + P.u (t-s) ∧ 0 < u ∧ u ≤ h ∧ h < f s+g t ∧
      tangentGap f g s t h (P.weight (t-s)) = 0 ∧
      jointMass F G s t u ≤ (u^2-(t-s)^2)/2 := by
  obtain ⟨x,hx,a,tz,pos,u,hu,n⟩ := h
  have tp := v.pos
  have d := top P T x
  rw [a,mul_one] at d
  have k := (tangent hf hg v hx tz pos).2.2.2.1
  refine ⟨P.left T x,P.right T x,terrainH T x,2*T*u,k,?_,d,
    mul_pos (by positivity) hu.1,mul_le_mul_of_nonneg_left hu.2 (by positivity),
    outer tp tz pos,?_,?_⟩
  · rw [diff]
    exact shift_lt hf hg v hx tz pos
  · rw [diff]
    exact (inner tp tz).2
  simpa [left,right,terrainH,terrainShift,change] using mass n

end SquarePeg.ArcReturn.PairedDepths.ShiftChart
end
