import SquarePeg.TransportMark

/-! Interior returns in a fixed strip and the absolute prediction parameter. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {d : ℝ}

open Exchange

def probe (j : Test) (γ : ℝ → ℂ) (p q : Plane) : I → ℂ :=
  prediction j γ ∘ Path.segment p q

structure Joined (j : Test) (a : Sectors γ) (p q : Plane) (d : ℝ) (S : Set Plane) :
    Prop where
  connected : IsPreconnected S
  ordered : S ⊆ band 1
  pos : ∀ x ∈ S, 0 < a.ρ (prediction j γ x)
  left : p ∈ S
  right : q ∈ S
  start : base j p = d
  finish : base j q = d

variable {p q : Plane} {S : Set Plane} {j : Test}

namespace Joined
variable (t : Joined j a p q d S)
include t

theorem constant (x : I) : base j (Path.segment p q x) = d := by
  change base j (AffineMap.lineMap p q (x:ℝ)) = d
  have u := t.start
  have v := t.finish
  by_cases g : j.sign = 1
  · simp [base,g,AffineMap.lineMap_apply_module] at u v ⊢
    rw [show p.2 = d+1 by linarith,show q.2 = d+1 by linarith]
    ring
  simp [base,g,AffineMap.lineMap_apply_module] at u v ⊢
  rw [u,v]
  ring

theorem within (x : I) : Path.segment p q x ∈ band 1 :=
  (band_convex 1).lineMap_mem (t.ordered t.left) (t.ordered t.right) x.property

theorem initial : 0 < a.ρ (probe j γ p q 0) := by
  simpa [probe] using t.pos _ t.left

theorem final : 0 < a.ρ (probe j γ p q 1) := by
  simpa [probe] using t.pos _ t.right

theorem nontrivial (h : Calibrated a) (x : I) : probe j γ p q x ≠ γ d := by
  have e := (apart j h (t.within x)).1
  rwa [t.constant] at e

theorem bottom (h : Calibrated a) (x : I) (b : a.ρ (probe j γ p q x) = 0) :
    reading j a (Path.segment p q x) ∈ Ioo d (d+1) ∧
      probe j γ p q x = γ (reading j a (Path.segment p q x)) := by
  have r := read j h (show Path.segment p q x ∈ live j γ from
    ⟨t.within x,(a.boundary _).mp b⟩)
  rw [t.constant] at r
  exact ⟨r.1,r.2.1⟩

theorem interior {x : I} (b : a.ρ (probe j γ p q x) = 0) : x ∈ Ioo (0:I) 1 := by
  refine ⟨lt_of_le_of_ne bot_le ?_,lt_of_le_of_ne le_top ?_⟩
  · rintro rfl
    exact t.initial.ne b.symm
  rintro rfl
  exact t.final.ne b.symm

end Joined

theorem probe_cont (j : Test) (h : Calibrated a) (p q : Plane) :
    Continuous (probe j γ p q) :=
  (j.continuous h.cont).2.2.1.comp (Path.segment p q).continuous

end SquarePeg.Transport
