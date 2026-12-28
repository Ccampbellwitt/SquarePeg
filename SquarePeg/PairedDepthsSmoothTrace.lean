import SquarePeg.PairedDepthsActionBand

/-! # A connected family for each smoothing, in physical coordinates -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Lattice Set

variable {f g F G : ℝ → ℝ} {R : DepthTriple → ℝ} {ε b c T L : ℝ}

theorem smooth_trace (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) (tl : 12*T ≤ L)
    (path : Passage (terrainU F G T ε) b c) (pc : 0 ≤ c) (cr : Continuous R)
    (lower : ∀ p, c ≤ R p) (top : ∀ p, T ≤ cutoff p → R p = c) :
    ∃ C : Set DepthTriple, IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, NonnegativeInner f g p ∧ p ∈ actionBand f g F G T R ε) ∧
      (∃ p ∈ C, depthAction F G p = R p) ∧ ∃ q ∈ C, T ≤ cutoff q := by
  have tp := ep.trans et
  have reg := terrain_regular w hf hg cf cg e j ep et (by linarith)
  have cp := terrain_point_cont T ε
  obtain ⟨m,sel⟩ := selected_of_outer w hf hg cf cg tp tl reg cp (terrain_tangent hf hg ep et)
  have at_top (x : Vec) (hx : x 0 = 1) : T ≤ cutoff (terrainPoint T ε x) := by
    have h := (smooth_cut ep (terrain_top T ε x)).1
    rw [hx,mul_one] at h
    exact h
  obtain ⟨S,sub,compact,connected,⟨x,hx,eq⟩,⟨y,hy,t⟩⟩ :=
    component_at_test reg sel path pc (cr.comp cp) (fun _ _ => lower _)
      (fun z _ h => top _ (at_top z h))
  refine ⟨terrainPoint T ε '' S,compact.image cp,connected.image _ cp.continuousOn,?_,
    ⟨_,⟨x,hx,rfl⟩,(depthAction_terrain _ _ _ _ x).trans eq⟩,
    ⟨_,⟨y,hy,rfl⟩,at_top y t⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨d,tg,nn,hi⟩ := sub hz
  have pos := (sel.inside z d nn).2.2.2
  exact ⟨(terrain_tangent hf hg ep et d tg pos).2.2.2.1,terrain_in_band ep et d tg pos hi⟩

end SquarePeg.ArcReturn.PairedDepths
end
