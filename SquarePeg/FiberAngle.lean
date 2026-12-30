import SquarePeg.JointBoundary
import SquarePeg.PhysicalWinding

/-! The selector as the imaginary part of the marked residual.
An argument lift, normalized on the left half-plane, records the signed
mass at the other endpoint. The lift works simultaneously over a family
of physical zeros, with no connectedness requirement on its base. -/

noncomputable section
namespace SquarePeg.FiberAngle
open Set Real LocalDegree TurningSectors FoldTransport PhysicalSideIndex
  DiagonalFibers JointBoundary Mirror AlignedIncidence
open scoped unitInterval

variable {D : Collar} {H : Kept D × I → ℝ} {U : Set (Zeros H)}

def signal (B : Gate U) (z : Kept D) (t : I) : ℂ :=
  ⟨H (z,t), B.b (z.val.val,t)⟩

theorem signal_cont (ch : Continuous H) (B : Gate U) :
    Continuous (fun p : Kept D × I => signal B p.1 p.2) := by
  have cb : Continuous (fun p : Kept D × I => B.b (p.1.val.val,p.2)) :=
    B.cb.comp ((continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have c : Continuous (fun p : Kept D × I =>
      (H p : ℂ) + (B.b (p.1.val.val,p.2) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp ch).add
      ((Complex.continuous_ofReal.comp cb).mul continuous_const)
  exact c.congr fun p => Complex.re_add_im (signal B p.1 p.2)

theorem signal_ne_zero (B : Gate U) (z : Kept D) (hz : D.g z.val.val = 0)
    (t : I) : signal B z t ≠ 0 := by
  intro e
  let x : Zeros H := ⟨(z,t),congrArg Complex.re e⟩
  have h : B.b (embed x) = 0 := congrArg Complex.im e
  by_cases m : x ∈ U
  · exact (B.pos x hz m).ne' h
  exact (B.neg x hz m).ne h

/-- The sign is fixed by the upward cut and the increasing marker. -/
theorem signal_change (ch : Continuous H) (cl : IsClopen U) (B : Gate U)
    (z : Kept D) (hz : D.g z.val.val = 0) :
    change (signal B z) =
      PhysicalWinding.branch (signal B z 1) - PhysicalWinding.branch (signal B z 0)
        - 2 * π * (mass ch z U : ℝ) := by
  let T := test ch (one_cont H) (fiber_cont z)
  let V := includeRoot H z ⁻¹' U
  have v : IsClopen V := cl.preimage (include_cont z)
  let P := T.piece V v
  have eq : mass ch z U = P.index 0 1 := T.evaluate v P (T.prescribed _ v)
  have c : Continuous (signal B z) := (signal_cont ch B).comp (fiber_cont z)
  rw [eq]
  refine PhysicalWinding.edge_change (signal B z) c (signal_ne_zero B z hz) P ?_
  intro t e
  let r : Zeros (H ∘ fiber z) := ⟨t,e⟩
  have j : P.jump ⟨t,e⟩ = V.indicator T.j r := T.prescribed V v r
  change P.jump ⟨t,e⟩ = if 0 < B.b (embed (includeRoot H z r)) then 1 else 0
  rw [j]
  by_cases m : r ∈ V
  · rw [indicator_of_mem m,if_pos (B.pos (includeRoot H z r) hz m)] <;> rfl
  rw [indicator_of_notMem m,if_neg (not_lt.mpr (B.neg (includeRoot H z r) hz m).le)]

theorem endpoint (ch : Continuous H) (cl : IsClopen U) (B : Gate U)
    (z : Kept D) (hz : D.g z.val.val = 0) {θ : I → ℝ}
    (read : Reads (signal B z) θ) (start : θ 0 = PhysicalWinding.branch (signal B z 0)) :
    θ 1 = PhysicalWinding.branch (signal B z 1) - 2 * π * (mass ch z U : ℝ) := by
  have h := signal_change ch cl B z hz
  rw [read.eval,start] at h
  linarith

/-- The base may be the entire physical slice. The initial marker
has negative determinant. No normalization of the final lift is assumed. -/
theorem family {X : Type*} [TopologicalSpace X] (ch : Continuous H)
    (cl : IsClopen U) (B : Gate U) {a : X → Kept D} (ca : Continuous a)
    (level_zero : ∀ x, D.g (a x).val.val = 0) (left : ∀ x, H (a x,0) < 0) :
    ∃ θ : X × I → ℝ, Continuous θ ∧ ∀ x,
      Reads (signal B (a x)) (fun t => θ (x,t)) ∧
      θ (x,0) = PhysicalWinding.branch (signal B (a x) 0) ∧
      θ (x,1) = PhysicalWinding.branch (signal B (a x) 1) -
        2 * π * (mass ch (a x) U : ℝ) := by
  let Z := fun p : X × I => signal B (a p.1) p.2
  have c : Continuous Z := (signal_cont ch B).comp ((ca.comp continuous_fst).prodMk continuous_snd)
  have nz (p : X × I) : Z p ≠ 0 := signal_ne_zero B _ (level_zero p.1) p.2
  let F := fun p : X × I => bearing (Z p) / bearing (Z (p.1,0))
  have cb := continuous_bearing c nz
  have cf : Continuous F := cb.div' (cb.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨h,q⟩ := NearestWinding.height_exists F cf (by intro x; simp [F])
  let β := fun x : X => Complex.arg (-Z (x,0)) - π
  have cn : Continuous (fun x : X => -Z (x,0)) :=
    (c.comp (continuous_id.prodMk (continuous_const (y := (0:I))))).neg
  have slit (x : X) : -Z (x,0) ∈ Complex.slitPlane := by
    have pos : 0 < (-Z (x,0)).re := by
      rw [Complex.neg_re]
      exact neg_pos.mpr (left x)
    exact Or.inl pos
  have arg : Continuous (fun x : X => Complex.arg (-Z (x,0))) :=
    continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp' (f := fun y : X => -Z (y,0)) (x := x)
        (Complex.continuousAt_arg (slit x)) cn.continuousAt
  have cβ : Continuous β := arg.sub continuous_const
  have eval (x : X) : Circle.exp (β x) = bearing (Z (x,0)) := by
    unfold β
    rw [Circle.exp_sub,div_eq_iff_eq_mul,← Complex.arg_neg_one]
    change bearing (-Z (x,0)) = bearing (Z (x,0)) * bearing (-1)
    rw [← bearing_mul (nz (x,0)) (by simp),mul_neg_one]
  let θ := fun p : X × I => h p * (2*π) + β p.1
  have ct : Continuous θ := (q.cont.mul continuous_const).add (cβ.comp continuous_fst)
  refine ⟨θ,ct,?_⟩
  intro x
  have rd : Reads (signal B (a x)) (fun t => θ (x,t)) := by
    refine ⟨ct.comp (continuous_const.prodMk continuous_id),fun t => ?_⟩
    change Circle.exp (h (x,t) * (2*π) + β x) = bearing (Z (x,t))
    rw [Circle.exp_add,q.reads,eval]
    exact div_mul_cancel _ _
  have start : θ (x,0) = PhysicalWinding.branch (signal B (a x) 0) := by
    rw [PhysicalWinding.branch,if_pos (show (signal B (a x) 0).re ≤ 0 from (left x).le)]
    change h (x,0) * (2*π) + β x = β x
    rw [q.top,zero_mul,zero_add]
  exact ⟨rd,start,endpoint ch cl B _ (level_zero x) rd start⟩

end SquarePeg.FiberAngle
