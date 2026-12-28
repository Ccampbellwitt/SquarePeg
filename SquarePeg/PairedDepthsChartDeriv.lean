import SquarePeg.PairedDepthsChartBase

/-! # Coordinate derivatives on a general cut -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftChart
open Lattice

variable {f g F G : ℝ → ℝ} {T : ℝ} {P : ShiftChart}

theorem action_cont (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (T : ℝ) (cu : Continuous P.u) : Continuous (P.action F G T) := by
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun z => (j z).continuousAt
  unfold action jointMass left right terrainH terrainShift
  fun_prop

theorem slopes (cf : Continuous f) (cg : Continuous g) (T : ℝ)
    (cu : Continuous P.u) (cw : Continuous P.weight) : Continuous (P.gradient f g T) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [gradient,tangentGap,leftChange,rightChange] <;>
    unfold left right terrainH terrainShift <;> fun_prop

private theorem chart_chain (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (der : ∀ z, HasDerivAt P.u (P.weight z) z) {z a b c : ℝ} {X : ℝ → Vec}
    (dy : HasDerivAt (fun w => T * X w 0) a z)
    (dh : HasDerivAt (fun w => terrainH T (X w)) b z)
    (dd : HasDerivAt (fun w => terrainShift T (X w)) c z) :
    let s := P.left T (X z)
    let t := P.right T (X z)
    let h := terrainH T (X z)
    HasDerivAt (fun w => P.action F G T (X w))
      (a*(leftChange f s t h + rightChange g s t h) + b*(f (s-h)+g (t-h)-h) +
        c*tangentGap f g s t h (P.weight (terrainShift T (X z)))) z := by
  let α := P.weight (terrainShift T (X z))
  have dt : HasDerivAt (fun w => P.right T (X w)) (a + α*c) z :=
    dy.add ((der _).comp z dd)
  have ds : HasDerivAt (fun w => P.left T (X w)) (a + α*c - c) z := dt.sub dd
  have df := ((e _).comp z ds).sub ((e _).comp z (ds.sub dh))
  have dg := ((j _).comp z dt).sub ((j _).comp z (dt.sub dh))
  have du := (df.add dg).add (((dd.pow 2).sub (dh.pow 2)).div_const 2)
  dsimp only
  convert du using 1
  unfold tangentGap leftChange rightChange α
  rw [diff]
  norm_num
  ring

private theorem coord_deriv (x : Vec) (i k : Axis) :
    HasDerivAt (fun z => change x i z k) (if k = i then 1 else 0) (x i) := by
  by_cases eq : k = i
  · simp only [change,if_pos eq]
    exact hasDerivAt_id' _
  simp only [change,if_neg eq]
  exact hasDerivAt_const _ _

theorem deriv (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (der : ∀ z, HasDerivAt P.u (P.weight z) z) (x : Vec) (i : Axis) :
    HasDerivAt (fun z => P.action F G T (change x i z)) (P.gradient f g T x i) (x i) := by
  have d := chart_chain (T := T) (X := change x i) e j der
    ((coord_deriv x i 0).const_mul T) ((coord_deriv x i 1).const_mul (2*T))
    (((coord_deriv x i 2).sub_const (1/2)).const_mul (12*T))
  dsimp only at d
  rw [change_same] at d
  fin_cases i <;> simpa [gradient] using d

end SquarePeg.ArcReturn.PairedDepths.ShiftChart
end
