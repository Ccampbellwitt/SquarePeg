import SquarePeg.SideBridge

/-! An actual inner Jordan collar. Its bottom has coincident endpoints.
Its top is exactly the low diagonal row. A common predicate on (B,c,t)
determines the clopen choices on the inner and outer sides. -/
noncomputable section
namespace SquarePeg.JordanSide
open Set LocalDegree TurningSectors FoldTransport ChartBundle JordanRows
  Mirror PolygonChart RhoAlphaConstruction PhysicalSideIndex
open scoped unitInterval
variable {γ : ℝ → ℂ} (D : ChartData γ) (w : JordanRows.Collar)

def prior (z : Window) := w.c z - line 0 w.d z.2

theorem prior_cont : Continuous (prior w) :=
  w.cc.sub ((line_cont _ _).comp continuous_snd)

theorem prior_rim (t : I) : prior w (low t) = w.b (low t) := by
  simp only [prior, JordanRows.Collar.b, low, line_end]

def vertex (γ : ℝ → ℂ) (z : Window) := predict (γ (w.c z)) (γ (prior w z))

def lengthAt (γ : ℝ → ℂ) (z : Window) := ‖vertex w γ z - γ (w.c z)‖

include D in
theorem vertex_cont : Continuous (vertex w γ) := by
  have a := D.cont
  have b := w.cc
  have c := prior_cont w
  unfold vertex predict
  fun_prop

include D in
theorem length_cont : Continuous (lengthAt w γ) :=
  ((vertex_cont D w).sub (D.cont.comp w.cc)).norm

include D in
theorem rim_pos (t : I) : 0 < lengthAt w γ (low t) := by
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  intro e
  unfold vertex at e
  rw [prior_rim] at e
  have m := (same_triangle _ _ _).mp e.symm
  rw [recover,sub_self,mul_zero,add_zero] at m
  exact D.inj _ _ (w.bc _).1 (w.bc _).2 m

/- A single positive threshold works across the whole rim. -/
include D in
theorem rim_floor : ∃ ε : ℝ, 0 < ε ∧ ∀ t, ε ≤ lengthAt w γ (low t) := by
  obtain ⟨t,_,h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((length_cont D w).comp low_cont).continuousOn
  exact ⟨_,rim_pos D w t,fun u => h (mem_univ u)⟩

variable {d : ℝ} (hd : 0 < d)

def inner : PhysicalSideIndex.Collar where
  f z := windingRho γ (vertex w γ z)
  g z := lengthAt w γ z - d
  cf := (LiftRedundancy.continuous_windingRho D.cont D.periodic D.inj).comp (vertex_cont D w)
  cg := (length_cont D w).sub continuous_const
  bottom z hz := by
    have e : prior w z = w.c z := by rw [prior,hz,line_start,sub_zero]
    have a : vertex w γ z = γ (w.c z) := by rw [vertex,e,predict]; ring
    change lengthAt w γ z - d < 0
    rw [lengthAt,a,sub_self,norm_zero]
    exact sub_neg.mpr hd

def observer (x : Kept (inner D w hd) × I) :=
  γ (line (prior w x.1.val.val) (w.c x.1.val.val) x.2)

def H (x : Kept (inner D w hd) × I) : ℝ :=
  let z := x.1.val.val
  let A := vertex w γ z
  let Q := γ (prior w z) + γ (w.c z) - A
  (Q-A).re * (observer D w hd x-A).im - (Q-A).im * (observer D w hd x-A).re

theorem H_cont : Continuous (H D w hd) := by
  have a := D.cont
  have b := w.cc
  have c := prior_cont w
  have v := vertex_cont D w
  unfold H observer line
  fun_prop

variable (E : ℂ → ℝ → I → Prop)

def inside := {x : Zeros (H D w hd) |
  E (γ (prior w x.val.1.val.val)) (w.c x.val.1.val.val) x.val.2}

def outside := {x : Zeros (w.marker D) | E x.val.1.val.1 x.val.1.val.2 x.val.2}


theorem inner_walls
    (walls : ∀ x ∈ inside D w hd E, x.val.1.val.val.1 ≠ 0 ∧ x.val.1.val.val.1 ≠ 1)
    (z : Kept (inner D w hd)) (h : z.val.val.1 = 0 ∨ z.val.val.1 = 1) :
    DiagonalFibers.mass (H_cont D w hd) z (inside D w hd E) = 0 := by
  have empty : DiagonalFibers.includeRoot (H D w hd) z ⁻¹' inside D w hd E = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have off := walls (DiagonalFibers.includeRoot (H D w hd) z x) hx
    exact h.elim off.1 off.2
  unfold DiagonalFibers.mass
  rw [empty]
  exact Weight.empty _

theorem inner_rim (small : ∀ t, d < lengthAt w γ (low t))
    (z : Kept (inner D w hd)) (edge : z.val.val.2 = 1)
    (zero : (inner D w hd).g z.val.val = 0) :
    DiagonalFibers.mass (H_cont D w hd) z (inside D w hd E) = 0 := by
  have e : z.val.val = low z.val.val.1 := Prod.ext rfl edge
  change lengthAt w γ z.val.val - d = 0 at zero
  rw [e] at zero
  exact ((sub_pos.mpr (small _)).ne' zero).elim

theorem rim_marker (t : I) (e : w.diag γ (low t) = 0)
    (r : (inner D w hd).f (low t) = 0) (a : 0 ≤ (inner D w hd).g (low t)) (u : I) :
    w.marker D (w.kd γ ⟨low t,e⟩,u) = H D w hd (⟨⟨low t,r⟩,a⟩,u) := by
  unfold JordanRows.Collar.marker
  rw [w.X_diag D]
  simp only [H,observer,vertex,JordanRows.Collar.kd,JordanRows.Collar.dKey,prior_rim]

/-- Both rows recover the scalar side index of one physical selection.
The hypotheses are on the collar and selected sets, with no prescribed
index, fiber mass, or comparison of residuals at the rim. -/
theorem physical_compare
    (small : ∀ t, d < lengthAt w γ (low t))
    (ci : IsClopen (inside D w hd E))
    (ei : ∀ x ∈ inside D w hd E, x.val.2 ≠ 0 ∧ x.val.2 ≠ 1)
    (walls : ∀ x ∈ inside D w hd E, x.val.1.val.val.1 ≠ 0 ∧ x.val.1.val.val.1 ≠ 1)
    (co : IsClopen (outside D w E))
    (eo : ∀ x ∈ outside D w E, x.val.2 ≠ 0 ∧ x.val.2 ≠ 1)
    (clear : w.ClearFor γ (w.chosen D (outside D w E))) :
    let L := Label.marked (H_cont D w hd) ci ei (inner_walls D w hd E walls)
      (inner_rim D w hd E small)
    let m := w.weights D co eo clear
    L.index = (m.diagonal D).row ∧ L.index = (m.lateral D).row := by
  let L := Label.marked (H_cont D w hd) ci ei (inner_walls D w hd E walls)
    (inner_rim D w hd E small)
  refine SideBridge.compare_initial D w (H_cont D w hd) L (inside D w hd E)
    (fun _ => rfl) co eo clear ?_ ?_ (rim_marker D w hd) ?_
  · intro t
    change windingRho γ (w.apex γ (low t)) = windingRho γ (vertex w γ (low t))
    rw [vertex,prior_rim]
    rfl
  · intro t _ _
    exact sub_nonneg.mpr (small t).le
  intro t _ _ _ u _ _
  change E (γ (prior w (low t))) (w.c (low t)) u ↔ E (γ (w.b (low t))) (w.c (low t)) u
  rw [prior_rim]

end SquarePeg.JordanSide
