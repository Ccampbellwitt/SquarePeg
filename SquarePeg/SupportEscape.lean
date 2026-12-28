import SquarePeg.MovingVertex

/-! An endpoint on the right support and a final escape through either of two walls. -/

noncomputable section
namespace SquarePeg.GapDeformation
open Set Support Exchange AlignedIncidence SideIndex
open scoped unitInterval

variable {G : Set ℂ} {ρ : ℂ → ℝ} {U B : I → ℂ} {D H : ℝ}

/-- If the second corner stays behind the right support, the first corner
lies weakly to the left and strictly above the anchor. -/
theorem support_wall_safe {x y : ℂ} (right : ∀ z, 0 ≤ ρ z → z.re ≤ D)
    (edge : y.re = D)
    (low : x.im ≤ y.im → x.re < D ∧ ∀ z, 0 ≤ ρ z → z.re ≤ x.re → z.im ≤ x.im) :
    Safe (probe ρ x y) := by
  rw [Safe, (probe_coords _ _ _).1, (probe_coords _ _ _).2]
  by_contra! bad
  have q := right _ (le_of_eq bad.2.symm)
  simp [second] at q
  have h : x.im ≤ y.im := by linarith
  obtain ⟨left,top⟩ := low h
  have p := top _ bad.1 (by simp [first]; linarith)
  simp [first] at p
  linarith

private theorem final_safe {x y : ℂ} (right : ∀ z, 0 ≤ ρ z → z.re ≤ D)
    (ceiling : ∀ z, 0 ≤ ρ z → z.im ≤ H)
    (escape : D < y.re + x.im - y.im ∨ H < x.im + y.re - x.re) :
    Safe (probe ρ x y) := by
  rw [Safe, (probe_coords _ _ _).1, (probe_coords _ _ _).2]
  by_contra! bad
  rcases escape with h | h
  · have q := right _ (le_of_eq bad.2.symm)
    simp [second] at q
    linarith only [q,h]
  · have p := ceiling _ bad.1
    simp [first] at p
    linarith only [p,h]

private theorem path_separation (cu : Continuous U) (cb : Continuous B)
    (apart : ∀ u v, U u ≠ B v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v, δ ≤ ‖U u - B v‖ := by
  let f : I × I → ℝ := fun p => ‖U p.1 - B p.2‖
  have c : Continuous f := by unfold f; fun_prop
  obtain ⟨p,_,least⟩ := isCompact_univ.exists_isMinOn univ_nonempty c.continuousOn
  have pos : 0 < f p := norm_pos_iff.mpr (sub_ne_zero.mpr (apart p.1 p.2))
  refine ⟨f p, pos, ?_⟩
  intro u v
  change f p ≤ f (u,v)
  exact least (mem_univ (u,v))

/-- Only anchors no higher than the higher endpoint need the upper-left
exclusion. The final escape may use a different wall at each moving point.
Disjointness of the two compact paths gives a positive lower bound on side length. -/
theorem support_escape (cr : Continuous ρ) (zero : ∀ z, ρ z = 0 ↔ z ∈ G)
    (right : ∀ z, 0 ≤ ρ z → z.re ≤ D) (ceiling : ∀ z, 0 ≤ ρ z → z.im ≤ H)
    (cu : Continuous U) (cb : Continuous B)
    (hu : ∀ u, U u ∈ G) (hb : ∀ v, B v ∈ G)
    (apart : ∀ u v, U u ≠ B v)
    (start : Changes (fun u => bearing (probe ρ (B 0) (U u))) 0 1)
    (ends : ∀ u : I, u = 0 ∨ u = 1 → (U u).re = D)
    (low : ∀ v, (B v).im ≤ max (U 0).im (U 1).im →
      (B v).re < D ∧ ∀ z, 0 ≤ ρ z → z.re ≤ (B v).re → z.im ≤ (B v).im)
    (final : ∀ u, D < (U u).re + (B 1).im - (U u).im ∨
      H < (B 1).im + (U u).re - (B 1).re) :
    ∃ δ : ℝ, 0 < δ ∧ Located G B U δ ∧ HasCenteredSquare G := by
  have walls (u : I) (e : u = 0 ∨ u = 1) (v : I) :
      Safe (probe ρ (B v) (U u)) := by
    have bound : (U u).im ≤ max (U 0).im (U 1).im := by
      rcases e with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact support_wall_safe (x := B v) (y := U u) right (ends u e)
      (fun h => low v (h.trans bound))
  have finish (u : I) : Safe (probe ρ (B 1) (U u)) :=
    final_safe (x := B 1) (y := U u) right ceiling (final u)
  obtain ⟨δ,pos,sep⟩ := path_separation cu cb apart
  have found := moving cr zero cu cb hu hb sep start walls finish
  exact ⟨δ,pos,found,found.square pos⟩

end SquarePeg.GapDeformation
