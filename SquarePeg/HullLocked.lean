import SquarePeg.HullHalf
import SquarePeg.HullFrame

/-!
# Both support readings of a genuine family retain one integer

Use the actual endpoint values from the single chart. No support
point is allowed on the open segment to either acute vertex.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology

variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ} {k : Chart γ}
  {b c d : T → ℝ} {p : T → ℂ} {x y : ℤ}

omit [TopologicalSpace T] in
theorem lock_low {r : T → ℝ} (n : ℤ) (e : ∀ t, r t = n - 1/8) :
    Locked r := by
  intro t j
  rw [e t,sub_right_comm,← Int.cast_sub]
  exact eighth_safe _

omit [TopologicalSpace T] in
theorem lock_high {r : T → ℝ} (n : ℤ) (e : ∀ t, r t = 1/8 - n) :
    Locked r := by
  intro t j
  rw [e t,sub_sub,← Int.cast_add,abs_sub_comm]
  exact eighth_safe _

namespace Frame
variable (a : Frame k b c d p) (turn : ∀ t, Turns γ (b t) (c t) (p t))
  (fx : ∀ t, k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
  (gy : ∀ t, k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y)

theorem fl (t : T) : (a.sweep turn fx gy).F.angle t (d t-1) = -1/8 := by
  change k.angle (p t) (γ (c t)) (γ (d t)) (-1/8) (d t-1) = _
  unfold Chart.angle Chart.access
  rw [a.per.sub_eq]
  ring

theorem fr (t : T) : (a.sweep turn fx gy).F.angle t (b t) = x-1/8 := by
  change k.angle (p t) (γ (c t)) (γ (d t)) (-1/8) (b t) = _
  rw [(k.ends _ _ _ _).1,fx t]

theorem gl (t : T) : (a.sweep turn fx gy).G.angle t (c t) = 1/8-y := by
  change k.angle (p t) (γ (b t)) (γ (d t)) (1/8) (c t) = _
  rw [(k.ends _ _ _ _).2,gy t]

theorem gr (t : T) : (a.sweep turn fx gy).G.angle t (d t) = 1/8 :=
  k.base _ _ _ _

theorem fixed {z : ℝ} (sz : Supports γ z) :
    Locked ((a.sweep turn fx gy).F.read z) ∧
    Locked ((a.sweep turn fx gy).G.read z) := by
  have hp (t) : Behind γ univ (p t) :=
    ((turn t).behind a.cg (a.ord t).1.le).mono (subset_univ _)
  constructor
  · apply Window.locked _ sz _ _ hp (fun t => mem_range_self _)
    · apply lock_low 0
      intro t
      rw [a.fl turn fx gy,Int.cast_zero,zero_sub,neg_div]
    exact lock_low x (a.fr turn fx gy)
  apply Window.locked _ sz _ _ hp (fun t => mem_range_self _)
  · exact lock_high y (a.gl turn fx gy)
  apply lock_high 0
  intro t
  rw [a.gr turn fx gy,Int.cast_zero,sub_zero]

end Frame
end SquarePeg.Hull
