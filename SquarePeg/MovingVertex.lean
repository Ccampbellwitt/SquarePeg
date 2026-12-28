import SquarePeg.GapDeformation

/-! A moving vertex on the original curve and a quantitative square. -/

noncomputable section
namespace SquarePeg.GapDeformation
open Set Support Exchange AlignedIncidence SideIndex
open scoped unitInterval

variable {G : Set ℂ} {ρ : ℂ → ℝ} {U B : I → ℂ} {δ D : ℝ}

/-- Preserve the actual two arcs and side-length bound of the witness. -/
def Located (G : Set ℂ) (B U : I → ℂ) (δ : ℝ) : Prop :=
  ∃ u v : I, B v ∈ G ∧ U u ∈ G ∧ first (B v) (U u) ∈ G ∧
    second (B v) (U u) ∈ G ∧ δ ≤ ‖U u - B v‖

theorem Located.square (h : Located G B U δ) (pos : 0 < δ) : HasCenteredSquare G := by
  obtain ⟨u,v,hb,hu,hp,hq,sep⟩ := h
  have hne := norm_pos_iff.mp (pos.trans_le sep)
  have per : first (B v) (U u) - U u = Complex.I * (second (B v) (U u) - B v) := by
    unfold first second
    linear_combination (B v - U u) * Complex.I_sq
  have neq : second (B v) (U u) - B v ≠ 0 := by
    intro eq
    rw [eq,mul_zero] at per
    unfold first at per
    unfold second at eq
    apply hne
    linear_combination (eq - per) / 2
  exact square_of_centered_diagonals hb hu hq hp neq per (by unfold first second; ring)

/-- Move the anchor along the second arc while testing the entire first arc. -/
theorem moving (cr : Continuous ρ) (zero : ∀ z, ρ z = 0 ↔ z ∈ G)
    (cu : Continuous U) (cb : Continuous B)
    (hu : ∀ u, U u ∈ G) (hb : ∀ v, B v ∈ G)
    (sep : ∀ u v, δ ≤ ‖U u - B v‖)
    (start : Changes (fun u => bearing (probe ρ (B 0) (U u))) 0 1)
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, Safe (probe ρ (B v) (U u)))
    (finish : ∀ u : I, Safe (probe ρ (B 1) (U u))) : Located G B U δ := by
  let F := fun w : I × I => probe ρ (B w.2) (U w.1)
  have cf : Continuous F := by unfold F probe; fun_prop
  obtain ⟨u,v,e⟩ := hit F cf start ends finish
  obtain ⟨p,q⟩ := probe_coords ρ (B v) (U u)
  unfold F at e
  rw [e,Complex.zero_re] at p
  rw [e,Complex.zero_im] at q
  exact ⟨u,v,hb v,hu u,(zero _).mp p.symm,(zero _).mp q.symm,sep u v⟩

theorem strip_escape (cr : Continuous ρ) (zero : ∀ z, ρ z = 0 ↔ z ∈ G)
    (right : ∀ z : ℂ, D < z.re → ρ z < 0)
    (cu : Continuous U) (cb : Continuous B)
    (hu : ∀ u, U u ∈ G) (hb : ∀ v, B v ∈ G)
    (start : Changes (fun u => bearing (probe ρ (B 0) (U u))) 0 1)
    (ends : ∀ u : I, u = 0 ∨ u = 1 → (U u).re = D)
    (pos : 0 < δ) (above : ∀ u v, δ ≤ (B v).im - (U u).im)
    (final : ∀ u, D < (U u).re + ((B 1).im - (U u).im)) :
    Located G B U δ ∧ HasCenteredSquare G := by
  have safe (u v : I) (e : D < (U u).re + ((B v).im - (U u).im)) :
      Safe (probe ρ (B v) (U u)) := by
    apply Or.inr
    rw [(probe_coords _ _ _).2]
    apply ne_of_lt
    apply right
    simp [second]
    linarith
  have sep (u v : I) : δ ≤ ‖U u - B v‖ := by
    have a := Complex.abs_im_le_norm (U u - B v)
    rw [Complex.sub_im] at a
    refine (above u v).trans (le_trans ?_ a)
    rw [← neg_sub]
    exact neg_le_abs _
  have located := moving cr zero cu cb hu hb sep start (fun u h v =>
    safe u v (by rw [ends u h]; linarith [above u v])) (fun u => safe u 1 (final u))
  exact ⟨located,located.square pos⟩

end SquarePeg.GapDeformation
