import SquarePeg.HullLocked

/-!
# Read both long-gap limits at fixed supporting parameters

The C and B accesses are read at D. They need only have the same
integer limit on the indicated sequences, not be equal at any
genuine parent.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology

variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ} {k : Chart γ}
  {b c d : T → ℝ} {p : T → ℂ} {x y r : ℤ} {A H : ℝ}
  {f g : ℕ → T}

/-- The open gap D to B occupies the long arc. -/
structure LongDB (k : Chart γ) (b c d : T → ℝ) (p : T → ℂ)
    (f : ℕ → T) (A : ℝ) (r : ℤ) : Prop where
  atB : Tendsto (b ∘ f) atTop (𝓝 A)
  atC : Tendsto (c ∘ f) atTop (𝓝 A)
  atD : Tendsto (d ∘ f) atTop (𝓝 A)
  access : Tendsto (fun j => k.access (p (f j)) (γ (c (f j))) (γ (d (f j))) (-1/8))
    atTop (𝓝 (r:ℝ))

/-- The open gap C to D occupies the long arc. -/
structure LongCD (k : Chart γ) (b c d : T → ℝ) (p : T → ℂ)
    (g : ℕ → T) (H : ℝ) (r : ℤ) : Prop where
  atB : Tendsto (b ∘ g) atTop (𝓝 H)
  atC : Tendsto (c ∘ g) atTop (𝓝 H)
  atD : Tendsto (d ∘ g) atTop (𝓝 (H+1))
  access : Tendsto (fun j => k.access (p (g j)) (γ (b (g j))) (γ (d (g j))) (1/8))
    atTop (𝓝 (r:ℝ))

namespace Frame
variable (a : Frame k b c d p) (turn : ∀ t, Turns γ (b t) (c t) (p t))
  (fx : ∀ t, k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
  (gy : ∀ t, k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y)

theorem first_limit (e : LongDB k b c d p f A r) {z : ℝ} (hz : z ∈ Ioo (A-1) A) :
    Tendsto (((a.sweep turn fx gy).F.read z) ∘ f) atTop (𝓝 (-(r:ℝ))) := by
  have v := a.remote e.atC (a.collapse_P e.atB e.atC e.atD) e.access z hz
  apply v.congr'
  filter_upwards [(e.atD.sub_const 1).eventually (gt_mem_nhds hz.1),
    e.atB.eventually (lt_mem_nhds hz.2)] with j l h
  exact ((a.sweep turn fx gy).F.read_mid (t := f j)
    (show z ∈ Icc (d (f j)-1) (b (f j)) from ⟨le_of_lt l,le_of_lt h⟩)).symm

theorem second_limit (e : LongCD k b c d p g H r) {w : ℝ} (hw : w ∈ Ioo H (H+1)) :
    Tendsto (((a.sweep turn fx gy).G.read w) ∘ g) atTop (𝓝 (-(r:ℝ))) := by
  have cp : Tendsto (p ∘ g) atTop (𝓝 (γ H)) := by
    have eq : p ∘ g = fun j => γ (b (g j)) + γ (c (g j)) - γ (d (g j)) := by
      funext j
      rw [Function.comp_apply,a.B _,a.D _]
      ring
    rw [eq]
    have cd := (a.cg.tendsto _).comp e.atD
    rw [a.per H] at cd
    have u := a.cg.tendsto H
    simpa only [add_sub_cancel_right] using ((u.comp e.atB).add (u.comp e.atC)).sub cd
  have ne := (a.sep hw.1 (by linarith [hw.2])).symm
  have pp := k.at_remote cp (fun _ => a.mem _) (Eventually.of_forall (fun _ => a.off _ _)) ne
  have gc := (a.cg.tendsto H).comp e.atB
  have ep : ∀ᶠ j in atTop, γ w ≠ (γ ∘ (b ∘ g)) j :=
    (gc.eventually (isOpen_ne.mem_nhds ne.symm)).mono (fun _ h => Ne.symm h)
  have qq := k.at_remote gc (fun _ => k.boundary _) ep ne
  have t := (pp.sub qq).sub e.access
  rw [sub_self,zero_sub] at t
  apply t.congr'
  filter_upwards [e.atC.eventually (gt_mem_nhds hw.1),e.atD.eventually (lt_mem_nhds hw.2)]
    with j l h
  exact ((a.sweep turn fx gy).G.read_mid (t := g j)
    (show w ∈ Icc (c (g j)) (d (g j)) from ⟨le_of_lt l,le_of_lt h⟩)).symm

end Frame
end SquarePeg.Hull
