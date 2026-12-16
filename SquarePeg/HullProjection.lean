import SquarePeg.HullTail

/-!
# Support projections of an exhausted arc

A supporting mark is either on the arc or has a square reading
whose opposite point lies strictly behind the arc in every direction.
The two identities of the square give independent width estimates.
-/

noncomputable section
namespace SquarePeg.Hull
open Set

variable {γ : ℝ → ℂ} {s t : Set ℝ} {n D : ℂ} {a b c d l u : ℝ}

/-- The first alternative allows the limiting tips. -/
def ArcReading (γ : ℝ → ℂ) (s : Set ℝ) (D : ℂ) : Prop :=
  D ∈ γ '' s ∨ ∃ B ∈ γ '' s, ∃ C ∈ γ '' s, ∃ P, Behind γ s P ∧
    D = C+B-P ∧ D-P = Complex.I*(C-B)

theorem ArcReading.strict_bounds (h : ArcReading γ s D) (hn : n ≠ 0)
    (hab : a < b) (hcd : c < d)
    (f : ∀ x ∈ s, proj n (γ x) ∈ Icc a b)
    (g : ∀ x ∈ s, proj n (Complex.I * γ x) ∈ Icc c d) :
    proj n D ∈ Ioo (2*a-b) (2*b-a) ∧ proj n D ∈ Ioo (a-(d-c)) (b+(d-c)) := by
  rcases h with ⟨x,hx,rfl⟩ | ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,P,hP,e,j⟩
  · obtain ⟨f₁,f₂⟩ := f x hx
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  obtain ⟨w,hw,uw⟩ := hP n hn
  obtain ⟨z,hz,lz⟩ := hP (-n) (neg_ne_zero.mpr hn)
  have neg (p : ℂ) : proj (-n) p = -proj n p := by simp [proj, add_comm]
  rw [neg,neg] at lz
  have h₁ := (f z hz).1.trans_lt (neg_lt_neg_iff.mp lz)
  have h₂ := uw.trans_le (f w hw).2
  constructor
  · have eq : proj n D = proj n (γ y) + proj n (γ x) - proj n P := by
      rw [e]
      simp [proj]
      ring
    obtain ⟨x₁,x₂⟩ := f x hx
    obtain ⟨y₁,y₂⟩ := f y hy
    exact ⟨by linarith,by linarith⟩
  · have eq : proj n D = proj n (Complex.I * γ y) - proj n (Complex.I * γ x) + proj n P := by
      rw [sub_eq_iff_eq_add.mp j]
      simp [proj]
      ring
    obtain ⟨x₁,x₂⟩ := g x hx
    obtain ⟨y₁,y₂⟩ := g y hy
    exact ⟨by linarith,by linarith⟩

theorem projection_estimates {L U : ℂ} (hn : n ≠ 0)
    (hL : ArcReading γ s L) (hU : ArcReading γ s U)
    (lo : proj n L = l) (hi : proj n U = u)
    (ha : l ≤ a) (hb : b ≤ u) (hab : a < b) (hcd : c < d)
    (f : ∀ x ∈ s, proj n (γ x) ∈ Icc a b)
    (g : ∀ x ∈ s, proj n (Complex.I * γ x) ∈ Icc c d) :
    (l+u)/2 ∈ Ioo a b ∧ (u-l)/3 < b-a ∧ u-l < b-a + 2*(d-c) := by
  obtain ⟨⟨p,_⟩,⟨q,_⟩⟩ := hL.strict_bounds hn hab hcd f g
  obtain ⟨⟨_,r⟩,⟨_,w⟩⟩ := hU.strict_bounds hn hab hcd f g
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem proj_neg_dir (n p : ℂ) : proj (-n) p = -proj n p := by
  simp [proj, add_comm]

/-- An actual point beyond the midpoint exists without assuming arc compactness. -/
theorem ArcReading.above_midpoint (h : ArcReading γ s D) (hn : n ≠ 0)
    (below : ∀ x ∈ s, l ≤ proj n (γ x)) (lt : l < proj n D) :
    ∃ x ∈ s, (l + proj n D)/2 < proj n (γ x) := by
  rcases h with ⟨x,hx,rfl⟩ | ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,P,hP,e,_⟩
  · exact ⟨x,hx,by linarith⟩
  obtain ⟨z,hz,lz⟩ := hP (-n) (neg_ne_zero.mpr hn)
  rw [proj_neg_dir,proj_neg_dir] at lz
  have eq : proj n D = proj n (γ y) + proj n (γ x) - proj n P := by
    rw [e]
    simp [proj]
    ring
  by_cases w : proj n (γ y) ≤ proj n (γ x)
  · exact ⟨x,hx,by linarith [below z hz]⟩
  · exact ⟨y,hy,by linarith [below z hz]⟩

/-- Two exhausted arcs cannot be weakly separated in a direction where
the upper support has a reading on the first and the lower on the second. -/
theorem projection_overlap {L U : ℂ} (hn : n ≠ 0)
    (hU : ArcReading γ s U) (hL : ArcReading γ t L)
    (below : ∀ x ∈ s, proj n L ≤ proj n (γ x))
    (above : ∀ y ∈ t, proj n (γ y) ≤ proj n U)
    (lt : proj n L < proj n U) :
    ∃ x ∈ s, ∃ y ∈ t, proj n (γ y) < (proj n L + proj n U)/2 ∧
      (proj n L + proj n U)/2 < proj n (γ x) := by
  obtain ⟨x,hx,w⟩ := hU.above_midpoint hn below lt
  obtain ⟨y,hy,z⟩ := hL.above_midpoint (l := -proj n U) (neg_ne_zero.mpr hn)
    (fun y hy => by rw [proj_neg_dir]; exact neg_le_neg (above y hy))
    (by rw [proj_neg_dir]; exact neg_lt_neg lt)
  rw [proj_neg_dir,proj_neg_dir] at z
  exact ⟨x,hx,y,hy,by linarith,w⟩

end SquarePeg.Hull
