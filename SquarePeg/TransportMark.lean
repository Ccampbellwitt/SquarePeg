import SquarePeg.TransportBase

/-! Connectedness preserves the order, the fourth sign and positive scale. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ}

open SidePasting.Test Exchange

variable (j : Test) (h : Calibrated a) {K : Set Plane}
include h

theorem continuous_read : ContinuousOn (reading j a) (live j γ) := by
  obtain ⟨cx,_,cz,_⟩ := j.continuous h.cont
  have t (x : Plane) (hx : x ∈ live j γ) := j.shot (mem_range_self _) (mem_range_self _)
    (h.ne hx.1.1 hx.1.2)
  have xz : ContinuousOn (fun x => a.k.χ (atPair γ j.X x) (prediction j γ x))
      (live j γ) :=
    a.k.cont.comp (cx.prodMk cz).continuousOn (fun x hx =>
      ⟨a.on_curve (t x hx).atX,hx.2,(t x hx).zx.symm⟩)
  have zx : ContinuousOn (fun x => a.k.χ (prediction j γ x) (atPair γ j.X x))
      (live j γ) :=
    a.k.cont.comp (cz.prodMk cx).continuousOn (fun x hx =>
      ⟨a.on_curve hx.2,(t x hx).atX,(t x hx).zx⟩)
  exact (base_cont j).continuousOn.add ((xz.sub zx).add continuousOn_const)

theorem order (c : IsConnected K) (m : K ⊆ live j γ) :
    (∀ x ∈ K, reading j a x < leg j x) ∨ (∀ x ∈ K, leg j x < reading j a x) := by
  have r := ((continuous_read j h).mono m).sub (leg_cont j).continuousOn
  simpa only [Pi.sub_apply,sub_neg,sub_pos] using
    fixed_sign c r (fun x hx => sub_ne_zero.mpr (read j h (m hx)).2.2)

theorem side (miss : ¬ HasCenteredSquare (range γ)) (c : IsConnected K)
    (m : K ⊆ live j γ) :
    (∀ x ∈ K, a.ρ (companion j γ x) < 0) ∨ (∀ x ∈ K, 0 < a.ρ (companion j γ x)) := by
  apply fixed_sign c (a.cr.comp (j.continuous h.cont).2.2.2).continuousOn
  intro x hx e
  exact miss (j.square (mem_range_self _) (mem_range_self _)
    (h.ne (m hx).1.1 (m hx).1.2) (m hx).2 ((a.boundary _).mp e))

theorem protected_size (c : IsCompact K) (ne : K.Nonempty) (m : K ⊆ live j γ) :
    ∃ ε > 0, ∀ x ∈ K, ε ≤ dist (γ x.1) (γ x.2) := by
  have k : Continuous (fun x : Plane => dist (γ x.1) (γ x.2)) :=
    (h.cont.comp continuous_fst).dist (h.cont.comp continuous_snd)
  obtain ⟨p,t,l⟩ := c.exists_isMinOn ne k.continuousOn
  exact ⟨_,dist_pos.mpr (h.ne (m t).1.1 (m t).1.2),fun _ v => l v⟩

end SquarePeg.Transport
