import SquarePeg.PairedDepthsTerrainActionBase
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Coordinate derivatives of the smoothed action -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

variable {f g F G : ℝ → ℝ} {T ε : ℝ}

theorem terrain_cont (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (T ε : ℝ) : Continuous (terrainU F G T ε) := by
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun z => (j z).continuousAt
  unfold terrainU jointMass terrainS terrainT terrainH terrainShift smoothOffset
  fun_prop

theorem terrain_slopes (cf : Continuous f) (cg : Continuous g) (T : ℝ)
    (ep : 0 < ε) : Continuous (terrainD f g T ε) := by
  have cw : Continuous (fun d => smoothWeight d ε) := by
    unfold smoothWeight
    fun_prop (disch := intro d; positivity)
  have cd := cw.comp (show Continuous (terrainShift T) by unfold terrainShift; fun_prop)
  have cs : Continuous (terrainS T ε) := (terrain_point_cont T ε).fst
  have ct : Continuous (terrainT T ε) := (terrain_point_cont T ε).snd.fst
  have ch : Continuous (terrainH T) := (terrain_point_cont T ε).snd.snd
  apply continuous_pi
  intro i
  change Continuous (fun x => smoothWeight (terrainShift T x) ε) at cd
  fin_cases i <;> simp [terrainD,tangentGap,leftChange,rightChange] <;> fun_prop

private theorem offset_deriv (ep : 0 < ε) (d : ℝ) :
    HasDerivAt (fun z => smoothOffset z ε) (-smoothWeight d ε) d := by
  have h := (((hasDerivAt_id' d).pow 2).add_const (ε^2)).sqrt
    (show d^2 + ε^2 ≠ 0 by positivity)
  have p := (((h.sub (hasDerivAt_id' d)).sub_const ε).div_const 2)
  convert p using 1
  unfold smoothWeight
  have nz := (smooth_radius d ep).1.ne'
  norm_num
  field_simp
  ring

private theorem terrain_chain (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) {z a b c : ℝ} {X : ℝ → Vec}
    (dy : HasDerivAt (fun w => T * X w 0) a z)
    (dh : HasDerivAt (fun w => terrainH T (X w)) b z)
    (dd : HasDerivAt (fun w => terrainShift T (X w)) c z) :
    let s := terrainS T ε (X z)
    let t := terrainT T ε (X z)
    let h := terrainH T (X z)
    HasDerivAt (fun w => terrainU F G T ε (X w))
      (a*(leftChange f s t h + rightChange g s t h) + b*(f (s-h)+g (t-h)-h) +
        c*tangentGap f g s t h (smoothWeight (terrainShift T (X z)) ε)) z := by
  let α := smoothWeight (terrainShift T (X z)) ε
  have dt : HasDerivAt (fun w => terrainT T ε (X w)) (a - -α*c) z :=
    dy.sub ((offset_deriv ep _).comp z dd)
  have ds : HasDerivAt (fun w => terrainS T ε (X w)) (a - -α*c - c) z := dt.sub dd
  have df := ((e _).comp z ds).sub ((e _).comp z (ds.sub dh))
  have dg := ((j _).comp z dt).sub ((j _).comp z (dt.sub dh))
  have du := (df.add dg).add (((dd.pow 2).sub (dh.pow 2)).div_const 2)
  dsimp only
  convert du using 1
  unfold tangentGap leftChange rightChange α
  rw [terrain_diff]
  norm_num
  ring

private theorem coord_deriv (x : Vec) (i k : Axis) :
    HasDerivAt (fun z => change x i z k) (if k = i then 1 else 0) (x i) := by
  by_cases eq : k = i
  · simp only [change,if_pos eq]
    exact hasDerivAt_id' _
  simp only [change,if_neg eq]
  exact hasDerivAt_const _ _

theorem terrain_deriv (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (T : ℝ) (ep : 0 < ε) (x : Vec) (i : Axis) :
    HasDerivAt (fun z => terrainU F G T ε (change x i z)) (terrainD f g T ε x i) (x i) := by
  have d := terrain_chain (T := T) (X := change x i) e j ep
    ((coord_deriv x i 0).const_mul T) ((coord_deriv x i 1).const_mul (2*T))
    (((coord_deriv x i 2).sub_const (1/2)).const_mul (12*T))
  dsimp only at d
  rw [change_same] at d
  fin_cases i <;> simpa [terrainD] using d

end SquarePeg.ArcReturn.PairedDepths
end
