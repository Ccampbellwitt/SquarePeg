import SquarePeg.PairedDepthsFlowEdge
import SquarePeg.PairedDepthsFlowODE
import SquarePeg.PairedDepthsVelocity

/-! # Regular boxes for arbitrary Lipschitz velocities -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.FlowCut
open Set Lattice

variable {P : ℝ → ShiftChart} {L T ε : ℝ} {f g F G : ℝ → ℝ} {θ : ℝ × ℝ → ℝ}

/-- The comparison of edges is the only part that needs information
about all the slices at once, in addition to joint continuity. -/
theorem regular (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (v : Valid P T) (tl : 6*T ≤ L) :
    RegularBox (action P F G T) (gradient P f g T) := by
  have reg (x : Vec) := ShiftChart.regular w hf hg cf cg e j (v.at_slice x) tl
  exact ⟨action_cont e j v,slopes cf cg v,edges v e j,
    fun x => (reg x).critical x,fun x => (reg x).left x,fun x => (reg x).right x,
    fun x => (reg x).blocked x⟩

theorem tangent (hf : InCone f) (hg : InCone g) (v : Valid P T)
    {x : Vec} (h : x ∈ domain) (k : Tangent (gradient P f g T) x)
    (p : 0 < gradient P f g T x 0) :
    0 < x 0 ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 ∧
      NonnegativeInner f g (point P T x) ∧ T*x 0 ≤ cutoff (point P T x) ∧
      cutoff (point P T x) ≤ 2*(T*x 0) :=
  ShiftChart.tangent hf hg (v.at_slice x) h k p

/-- At each positive tangency, the derivative in the shift variable
approximates the chosen function of the two outer marks. -/
def Approximates (P : ℝ → ShiftChart) (T : ℝ) (θ : ℝ × ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ y s t, s ∈ Icc 0 (2*T) → t ∈ Icc 0 (2*T) → |t-s| ≤ T →
    t = y + (P y).u (t-s) → |(P y).weight (t-s) - θ (s,t)| ≤ ε

theorem exists_approx (tp : 0 < T) (ep : 0 < ε) (ct : Continuous θ)
    (rng : ∀ x, θ x ∈ Icc 0 1) : ∃ P, Valid P T ∧ Approximates P T θ ε := by
  obtain ⟨v,K,cv,bv,lip,lo,hi,ap⟩ := exists_velocity tp ep ct rng
  obtain ⟨t,c,mono,initial,ode⟩ := exists_shift_flow cv bv lip
  let P : ℝ → ShiftChart := fun y => ⟨fun z => t y z-y,fun z => v z (t y z)⟩
  have cw : Continuous (fun p : ℝ × ℝ => (P p.1).weight p.2) :=
    cv.comp (continuous_snd.prodMk c)
  refine ⟨P,⟨?_,c.sub continuous_fst,cw,?_⟩,?_⟩
  · intro y
    have eq : (P y).u 0 = 0 := sub_eq_zero.mpr (initial y)
    have der (z : ℝ) : HasDerivAt (P y).u ((P y).weight z) z := (ode y z).sub_const y
    have range (z) : (P y).weight z ∈ Icc 0 1 := bv _ _
    exact ⟨tp,eq,der,cw.comp (continuous_const.prodMk continuous_id'),range,
      ShiftChart.primitive_cap tp eq der range (fun z => lo z _) (fun z => hi z _)⟩
  · intro z a b lt
    change a + (t a z-a) < b + (t b z-b)
    linarith only [show t a z < t b z from mono z lt]
  intro y s u hs hu h eq
  change u = y + (t y (u-s) - y) at eq
  change |v (u-s) (t y (u-s)) - θ (s,u)| ≤ ε
  rw [show t y (u-s) = u by linarith only [eq]]
  exact ap s hs u hu h

end SquarePeg.ArcReturn.PairedDepths.FlowCut
end
