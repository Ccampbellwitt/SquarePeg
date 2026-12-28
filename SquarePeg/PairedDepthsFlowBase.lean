import SquarePeg.PairedDepthsChartLevels

/-!
# Families of cuts ordered by their starting depth

Each horizontal slice has its own shift chart. The right outer mark
varies continuously and strictly increasingly with the starting
depth. We do not require differentiable dependence on that depth.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.FlowCut
open Set Lattice

structure Valid (P : ℝ → ShiftChart) (T : ℝ) : Prop where
  charts : ∀ y, (P y).Valid T
  offset : Continuous (fun x : ℝ × ℝ => (P x.1).u x.2)
  weights : Continuous (fun x : ℝ × ℝ => (P x.1).weight x.2)
  order : ∀ z, StrictMono (fun y => y + (P y).u z)

variable {P : ℝ → ShiftChart} {T : ℝ} {f g F G : ℝ → ℝ}

theorem Valid.pos (v : Valid P T) : 0 < T := (v.charts 0).pos

def slice (P : ℝ → ShiftChart) (T : ℝ) (x : Vec) := P (T*x 0)

def point (P : ℝ → ShiftChart) (T : ℝ) (x : Vec) :=
  (slice P T x).point T x

def action (P : ℝ → ShiftChart) (F G : ℝ → ℝ) (T : ℝ) (x : Vec) :=
  (slice P T x).action F G T x

def gradient (P : ℝ → ShiftChart) (f g : ℝ → ℝ) (T : ℝ) (x : Vec) :=
  (slice P T x).gradient f g T x

theorem Valid.at_slice (v : Valid P T) (x : Vec) : (slice P T x).Valid T :=
  v.charts _

theorem coord_cont (T : ℝ) : Continuous (fun x : Vec => (T*x 0,terrainShift T x)) := by
  unfold terrainShift
  fun_prop

theorem point_cont (v : Valid P T) : Continuous (point P T) := by
  have u : Continuous (fun x => (slice P T x).u (terrainShift T x)) :=
    v.offset.comp (coord_cont T)
  have r : Continuous (fun x => (slice P T x).right T x) :=
    (continuous_const.mul (continuous_apply 0)).add u
  have c : Continuous (terrainShift T) := by unfold terrainShift; fun_prop
  exact (r.sub c).prodMk (r.prodMk (by unfold terrainH; fun_prop))

theorem action_point (P : ℝ → ShiftChart) (F G : ℝ → ℝ) (T : ℝ) (x : Vec) :
    depthAction F G (point P T x) = action P F G T x :=
  ShiftChart.action_point _ _ _ _ _

theorem action_cont (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (v : Valid P T) : Continuous (action P F G T) := by
  have h : action P F G T = depthAction F G ∘ point P T :=
    funext (fun x => (action_point P F G T x).symm)
  rw [h]
  exact (depthAction_cont e j).comp (point_cont v)

theorem slopes (cf : Continuous f) (cg : Continuous g) (v : Valid P T) :
    Continuous (gradient P f g T) := by
  have c := point_cont v
  have u : Continuous (fun x => (slice P T x).weight (terrainShift T x)) :=
    v.weights.comp (coord_cont T)
  have l : Continuous (fun x => (slice P T x).left T x) := c.fst
  have r : Continuous (fun x => (slice P T x).right T x) := c.snd.fst
  have h : Continuous (terrainH T) := c.snd.snd
  apply continuous_pi
  intro i
  fin_cases i <;> simp [gradient,ShiftChart.gradient,tangentGap,leftChange,rightChange] <;> fun_prop

end SquarePeg.ArcReturn.PairedDepths.FlowCut
end
