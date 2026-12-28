import SquarePeg.PairedDepthsTerrainActionFaces

/-! # Small positive rails and the failed shortening on a smooth top cut -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

variable {f g F G : ℝ → ℝ} {T ε : ℝ}

private theorem terrain_mass {x : Vec} (v : terrainU F G T ε x ≤ 0) :
    jointMass F G (terrainS T ε x) (terrainT T ε x) (terrainH T x) ≤
      (terrainH T x ^ 2 - (terrainT T ε x - terrainS T ε x)^2)/2 := by
  rw [terrain_diff]
  unfold terrainU at v
  linarith only [v]

theorem terrain_rail (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) :
    ∀ η : ℝ, 0 < η → ∃ b ∈ Ioo 0 (min η 1), Rail (terrainU F G T ε) b := by
  intro η p
  have tp := ep.trans et
  have dt : 0 < 2*T := by positivity
  obtain ⟨m,mp,lb⟩ := short_floor hf hg cf cg e j tp
    (show T ≤ T+ε/2 by linarith only [ep])
  obtain ⟨b,bp,bl⟩ := exists_between (lt_min (lt_min p zero_lt_one) (div_pos mp dt))
  refine ⟨b,⟨bp,bl.trans_le (min_le_left _ _)⟩,?_⟩
  intro x hx y a
  by_contra! n
  have h : terrainH T x = 2*T*b := by rw [terrainH,a]
  have low := (smooth_cut ep (terrain_top T ε x)).1
  rw [y,mul_one] at low
  have bound := lb _ _ _ ⟨low,(terrain_bounds ep et hx).1⟩
    (h.symm ▸ mul_pos dt bp) (terrain_mass n)
  rw [h,mul_comm] at bound
  exact not_le.mpr ((lt_div_iff₀ dt).mp (bl.trans_le (min_le_right _ _))) bound

theorem terrain_failed_inner (hf : InCone f) (hg : InCone g)
    (ep : 0 < ε) (et : ε < T) (h : Failed (terrainU F G T ε) (terrainD f g T ε)) :
    ∃ s t h u, NonnegativeInner f g (s,t,h) ∧ SmoothTop f g F G T ε s t h u := by
  obtain ⟨x,hx,top,tz,pos,u,hu,v⟩ := h
  have tp := ep.trans et
  have d := terrain_top T ε x
  rw [top,mul_one] at d
  have outer := terrain_outer tp tz pos
  obtain ⟨inner,crit⟩ := terrain_inner tp tz
  have k := (terrain_tangent hf hg ep et hx tz pos).2.2.2.1
  refine ⟨terrainS T ε x,terrainT T ε x,terrainH T x,2*T*u,k,d,
    mul_pos (by positivity) hu.1,mul_le_mul_of_nonneg_left hu.2 (by positivity),
    outer,inner,?_,?_⟩
  · rw [terrain_diff]
    exact crit
  simpa [terrainS,terrainT,terrainH,terrainShift,change] using terrain_mass v

theorem terrain_failed (hf : InCone f) (hg : InCone g)
    (ep : 0 < ε) (et : ε < T) (h : Failed (terrainU F G T ε) (terrainD f g T ε)) :
    ∃ s t h u, SmoothTop f g F G T ε s t h u := by
  obtain ⟨s,t,z,u,_,hit⟩ := terrain_failed_inner hf hg ep et h
  exact ⟨s,t,z,u,hit⟩

theorem terrain_top_failures (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (fail : ∀ ε ∈ Ioo 0 T, Failed (terrainU F G T ε) (terrainD f g T ε)) :
    TopFailures f g F G T := by
  intro δ dp
  obtain ⟨ε,ep,small⟩ := exists_between (lt_min tp dp)
  obtain ⟨et,ed⟩ := lt_min_iff.mp small
  exact ⟨ε,⟨ep,ed⟩,terrain_failed hf hg ep et (fail ε ⟨ep,et⟩)⟩

end SquarePeg.ArcReturn.PairedDepths
end
