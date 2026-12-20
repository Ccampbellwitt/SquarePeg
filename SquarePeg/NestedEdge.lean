import SquarePeg.NestedBend

/-! Exact wall control for every zero even if the filling folds over itself. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Metric Exchange
variable {j : Test} {p q v : Plane} {S : Set Plane}

def push (j : Test) (a : Sectors γ) (p q : Plane) (d e : ℝ) :=
  bend j a p q e ∘ clamp j d e

theorem push_mem (a : Sectors γ) (j : Test) (p q : Plane) (d e : ℝ) (m : v ∈ band 1) :
    push j a p q d e v ∈ band 1 := bend_mem _ _ _ _ _ (clamp_mem _ _ _ m)

theorem push_half (g : e = 1 ∨ e = -1) (j : Test) (a : Sectors γ) (p q v : Plane)
    (d : ℝ) : push j a p q d e v ∈ half (base j) d e := by
  change 0 ≤ e * (base j (bend j a p q e (clamp j d e v)) - d)
  rw [bend_depth g]
  exact add_nonneg (clamp_half j d g v) (depth_pos _ _ _ _ _)

theorem push_edge (t : Transport.Joined j a p q d S) (e : ℝ) (x : I) :
    push j a p q d e (Path.segment p q x) = Path.segment p q x := by
  rw [push,Function.comp_apply,clamp_edge t]
  exact bend_eq a e (.inl ⟨x,rfl⟩)

theorem push_wall (g : e = 1 ∨ e = -1) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ)) (m : push j a p q d e v ∈ live j γ)
    (b : base j (push j a p q d e v) = d) : push j a p q d e v ∈ bottom p q := by
  let x := clamp j d e v
  have y := bend_depth g j a p q x d
  change base j (bend j a p q e x) = d at b
  rw [b,sub_self,mul_zero] at y
  have w : 0 ≤ e * (base j x - d) := clamp_half j d g v
  have z : depth j a p q x = 0 := by linarith [depth_pos j a p q x]
  have eq : push j a p q d e v = x := by
    change bend j a p q e x = x
    simp [bend,z]
  rw [eq] at m ⊢
  rcases mul_eq_zero.mp z with s|s
  · have closed : IsClosed (bottom p q) := (isCompact_range (Path.segment p q).continuous).isClosed
    exact (closed.mem_iff_infDist_zero (range_nonempty _)).mpr s
  exact (miss (j.square (mem_range_self _) (mem_range_self _)
    (h.ne m.1.1 m.1.2) m.2 ((a.boundary _).mp (abs_eq_zero.mp s)))).elim

def Genuine (j : Test) (γ : ℝ → ℂ) (S : Set Plane) :=
  ∀ v ∈ S, companion j γ v ∈ range γ

theorem genuine {T : Set Triple} (u : Parents a T) (h : Calibrated a) :
    Genuine Test.F γ (upper '' T) ∧ Genuine Test.E γ (lower '' T) := by
  constructor
  · rintro _ ⟨x,m,rfl⟩
    refine ⟨x.2.1,?_⟩
    simp only [upper,Transport.companion,Test.atPair,Test.W,← (u.2 x m).2.1]
    ring
  rintro _ ⟨x,m,rfl⟩
  refine ⟨x.1,?_⟩
  simp only [lower,Transport.companion,Test.atPair,Test.W,h.periodic _]
  rw [← neg_sub (γ x.2.1),(u.2 x m).2.1,mul_neg,← mul_assoc,Complex.I_mul_I]
  ring

def OnEdge (j : Test) (p q : Plane) (d : ℝ) (K : Set Plane) :=
  ∀ v ∈ K, base j v = d → v ∈ bottom p q

end SquarePeg.Nested
