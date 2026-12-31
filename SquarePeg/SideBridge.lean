import SquarePeg.JordanRows
import SquarePeg.PhysicalSideIndex

/-! Compare an initial scalar side index with both Jordan rows. The
two marked selections only have to agree on the shared edge, expressed
pointwise on actual marked zeros. No equality of signed masses is input. -/
noncomputable section
namespace SquarePeg.SideBridge
open Set LocalDegree TurningSectors FoldTransport PhysicalSideIndex ChartBundle
open scoped unitInterval

theorem same_mass {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X × I → ℝ} {g : Y × I → ℝ} (cf : Continuous f) (cg : Continuous g)
    (x : X) (y : Y) {U : Set (Zeros f)} {V : Set (Zeros g)} (cv : IsClopen V)
    (eq : ∀ t, g (y,t) = f (x,t))
    (same : ∀ t, ∀ a : f (x,t) = 0, ∀ b : g (y,t) = 0,
      (⟨(x,t),a⟩ : Zeros f) ∈ U ↔ (⟨(y,t),b⟩ : Zeros g) ∈ V) :
    DiagonalFibers.mass cf x U = DiagonalFibers.mass cg y V := by
  let p : Zeros (f ∘ fiber x) → Zeros (g ∘ fiber y) :=
    fun z => ⟨z.val,(eq z.val).trans z.property⟩
  have cp : Continuous p := continuous_subtype_val.subtype_mk _
  have h := (test cf (DiagonalFibers.one_cont f) (fiber_cont x)).compatible
    (test cg (DiagonalFibers.one_cont g) (fiber_cont y)) id continuous_id eq
    rfl rfl p cp (fun _ => rfl) (fun _ => rfl) (DiagonalFibers.includeRoot g y ⁻¹' V)
    (cv.preimage (DiagonalFibers.include_cont y))
  have e : p ⁻¹' (DiagonalFibers.includeRoot g y ⁻¹' V) =
      DiagonalFibers.includeRoot f x ⁻¹' U := by
    ext z
    exact (same z.val z.property (p z).property).symm
  rw [e] at h
  exact h.symm

variable {γ : ℝ → ℂ} (D : ChartData γ) (w : JordanRows.Collar)

/-- The retained rectangle may use a nonmonotone side test. The
identification of its rim with the diagonal gap row is enough. -/
theorem compare_initial {P : PhysicalSideIndex.Collar}
    {H : Kept P × I → ℝ} (ch : Continuous H) (L : Label P)
    (U : Set (Zeros H)) (lab : ∀ x, L.m x = DiagonalFibers.mass ch x U)
    {V : Set (Zeros (w.marker D))} (cv : IsClopen V)
    (ends : ∀ z ∈ V, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1)
    (clear : w.ClearFor γ (w.chosen D V))
    (res : ∀ t, w.diag γ (low t) = P.f (low t))
    (above : ∀ t, ∀ e : w.diag γ (low t) = 0,
      w.kd γ ⟨low t,e⟩ ∈ w.chosen D V → 0 ≤ P.g (low t))
    (sameH : ∀ t, ∀ e : w.diag γ (low t) = 0, ∀ d : P.f (low t) = 0,
      ∀ a : 0 ≤ P.g (low t), ∀ u,
      w.marker D (w.kd γ ⟨low t,e⟩,u) = H (⟨⟨low t,d⟩,a⟩,u))
    (same : ∀ t, ∀ e : w.diag γ (low t) = 0, ∀ d : P.f (low t) = 0,
      ∀ a : 0 ≤ P.g (low t), ∀ u, ∀ x : H (⟨⟨low t,d⟩,a⟩,u) = 0,
      ∀ y : w.marker D (w.kd γ ⟨low t,e⟩,u) = 0,
      (⟨(⟨⟨low t,d⟩,a⟩,u),x⟩ : Zeros H) ∈ U ↔
      (⟨(w.kd γ ⟨low t,e⟩,u),y⟩ : Zeros (w.marker D)) ∈ V) :
    let m := w.weights D cv ends clear
    L.index = (m.diagonal D).row ∧ L.index = (m.lateral D).row := by
  let m := w.weights D cv ends clear
  have diag : L.index = (m.diagonal D).row := by
    refine L.index_eq_row _ res ?_
    intro t e d
    change m.m (w.kd γ ⟨low t,e⟩) = L.read ⟨low t,d⟩
    by_cases a : 0 ≤ P.g (low t)
    · rw [Label.read,dif_pos a,lab]
      exact (same_mass ch (w.marker_cont D) ⟨⟨low t,d⟩,a⟩
        (w.kd γ ⟨low t,e⟩) cv (sameH t e d a) (same t e d a)).symm
    rw [Label.read,dif_neg a]
    by_contra ne
    exact a (above t e (m.support _ ne))
  exact ⟨diag,diag.trans (m.jordan_rows D)⟩

end SquarePeg.SideBridge
