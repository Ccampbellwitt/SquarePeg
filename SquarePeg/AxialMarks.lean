import SquarePeg.OuterTurns
import SquarePeg.AxialPrefix

/-!
# Genuine simultaneous axial marks

There is only one curve, family, probe, bearing lift and sequence
approaching the common real tip. The sign attached to each slot is
used in the finite count. It is not a transversality requirement on
the actual curve.
-/
noncomputable section
namespace SquarePeg.Axial
open Real Hull AlignedIncidence Set Filter Topology

variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ}

structure Chart (γ : ℝ → ℂ) (T : Type*) [TopologicalSpace T] where
  cg : Continuous γ
  per : Function.Periodic γ 1
  inj : ∀ m M, M-m < 1 → InjOn γ (Icc m M)
  start : T → ℝ
  stop : T → ℝ
  P : T → ℂ
  D : T → ℂ
  θ : T → ℝ → ℝ
  α : T → ℝ
  off : ∀ t z, z ∈ Icc (start t) (stop t) → γ z ≠ P t
  ct : ∀ t, ContinuousOn (θ t) (Icc (start t) (stop t))
  lift : ∀ t z, z ∈ Icc (start t) (stop t) →
    Circle.exp (2*π*θ t z) = bearing (γ z - P t)
  tip : ℝ
  seq : ℕ → T
  left : Tendsto (start ∘ seq) atTop (𝓝 tip)
  right : Tendsto (stop ∘ seq) atTop (𝓝 tip)

structure At (g : Chart γ T) (x : Hit) (u : T → ℝ) : Prop where
  cont : Continuous u
  mem : ∀ t, u t ∈ Icc (g.start t) (g.stop t)
  level : ∀ t, g.θ t (u t) = g.α t + (x.1.1 : ℝ)
  ray : ∀ t, ∃ r : ℝ, r ∈ Ioo (0:ℝ) 1 ∧
    (if x.1.2 then r < 1/2 else 1/2 < r) ∧
    γ (u t) = g.P t + (r:ℂ) * (g.D t - g.P t)

def Realizes (g : Chart γ T) (w : Row) :=
  ∃ l : List (Hit × (T → ℝ)), w = l.map Prod.fst ∧
    (∀ a ∈ l, At g a.1 a.2) ∧ l.Pairwise (fun a b => ∀ t, a.2 t < b.2 t)

variable {g : Chart γ T} {x y : Hit} {u v : T → ℝ}

theorem At.limit (a : At g x u) : Tendsto (u ∘ g.seq) atTop (𝓝 g.tip) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le g.left g.right
    (fun n => (a.mem (g.seq n)).1) (fun n => (a.mem (g.seq n)).2)

theorem At.enclosed (a : At g x u) (b : At g y v) (m : x.1.2 = true)
    (n : y.1.2 = false) (t : T) {s : Set ℝ} (f : v t ∈ s)
    (h : Behind γ s (g.P t)) : Behind γ s (γ (u t)) := by
  obtain ⟨r,hr,q,e⟩ := a.ray t
  obtain ⟨R,hR,Q,E⟩ := b.ray t
  simp [m] at q
  simp [n] at Q
  have cut : r/R ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hr.1 hR.1,(div_lt_one hR.1).mpr (by linarith)⟩
  convert h.segment f cut using 1
  rw [e,E,add_sub_cancel_left,Complex.ofReal_div,← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.1.ne')]

theorem At.behind (a : At g x u) (b : At g y v) (ne : x.1.1 ≠ y.1.1)
    (t : T) (uv : u t ≤ v t) : Behind γ (Icc (u t) (v t)) (g.P t) := by
  have sub := Icc_subset_Icc (a.mem t).1 (b.mem t).2
  refine angle_behind (θ := g.θ t) uv (fun _ h => g.off t _ (sub h))
    ((g.ct t).mono sub) (fun _ h => g.lift t _ (sub h)) ?_
  rw [b.level,a.level]
  rcases show x.1.1 + 1 ≤ y.1.1 ∨ y.1.1 + 1 ≤ x.1.1 by omega with h|h
  · have q : (x.1.1 : ℝ) + 1 ≤ y.1.1 := by exact_mod_cast h
    linarith [le_abs_self (g.α t + y.1.1 - (g.α t + x.1.1))]
  have q : (y.1.1 : ℝ) + 1 ≤ x.1.1 := by exact_mod_cast h
  linarith [neg_le_abs (g.α t + y.1.1 - (g.α t + x.1.1))]

variable [PreconnectedSpace T] {z : Hit} {r : T → ℝ}

theorem no_peak (a : At g x u) (b : At g y v) (c : At g z r)
    (i : x.1.2 = true) (j : y.1.2 = false) (k : z.1.2 = true)
    (l : ∀ t, u t < v t) (m : ∀ t, v t < r t) :
    x.1.1 = y.1.1 ∧ y.1.1 = z.1.1 := by
  by_contra bad
  have h (t : T) : Behind γ (Icc (u t) (r t)) (g.P t) := by
    by_cases q : x.1.1 = y.1.1
    · have ne : y.1.1 ≠ z.1.1 := fun e => bad ⟨q,e⟩
      exact (b.behind c ne t (m t).le).mono (Icc_subset_Icc (l t).le le_rfl)
    exact (a.behind b q t (l t).le).mono (Icc_subset_Icc le_rfl (m t).le)
  have f : Outer γ u r := ⟨g.cg,g.per,g.inj,a.cont,c.cont,
    fun t => (l t).trans (m t),
    fun t => a.enclosed b i j t ⟨(l t).le,(m t).le⟩ (h t),
    fun t => c.enclosed b k j t ⟨(l t).le,(m t).le⟩ (h t)⟩
  exact f.no_common a.limit c.limit

end SquarePeg.Axial
