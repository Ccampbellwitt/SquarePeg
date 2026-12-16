import SquarePeg.ClampedChord

/-!
# An intermediate value on a moving arc

Test a fixed real parameter by clamping it to each actual parameter
interval. A transition from less to more than half a turn forces
an interior crossing at the parameter itself. The contacts do not
need to be discrete, and no choice of roots is made.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Real AlignedIncidence

variable {T : Type*} [TopologicalSpace T]
variable {γ : ℝ → ℂ} {l h : T → ℝ} {p q : T → ℂ}

structure Window (γ : ℝ → ℂ) (l h : T → ℝ) (p q : T → ℂ) where
  lo : Continuous l
  hi : Continuous h
  ord : ∀ t, l t ≤ h t
  angle : T → ℝ → ℝ
  cont : ContinuousOn (Function.uncurry angle) {u | u.2 ∈ Icc (l u.1) (h u.1)}
  avoids : ∀ t z, z ∈ Icc (l t) (h t) → γ z ≠ p t ∧ γ z ≠ q t
  lift : ∀ t z, z ∈ Icc (l t) (h t) →
    Circle.exp (2*π*angle t z) = bearing (γ z-p t)/bearing (γ z-q t)
  left : ∀ t, |angle t (l t)| ≠ 1/2
  right : ∀ t, |angle t (h t)| ≠ 1/2

namespace Window
variable (w : Window γ l h p q)

def read (z : ℝ) (t : T) := w.angle t (max (l t) (min z (h t)))

theorem continuous_read (z : ℝ) : Continuous (w.read z) := by
  have cl := w.lo.max ((continuous_const (y := z)).min w.hi)
  exact w.cont.comp_continuous (continuous_id.prodMk cl)
    (fun t => ⟨le_max_left _ _,max_le (w.ord t) (min_le_right _ _)⟩)

theorem read_left {t : T} {z : ℝ} (hz : z ≤ l t) :
    w.read z t = w.angle t (l t) := by
  rw [read,max_eq_left ((min_le_left _ _).trans hz)]

theorem read_right {t : T} {z : ℝ} (hz : h t ≤ z) :
    w.read z t = w.angle t (h t) := by
  rw [read,min_eq_right hz,max_eq_right (w.ord t)]

theorem read_mid {t : T} {z : ℝ} (hz : z ∈ Icc (l t) (h t)) :
    w.read z t = w.angle t z := by
  rw [read,min_eq_left hz.2,max_eq_right hz.1]

/-- The point lies strictly inside both the arc and the moving segment. -/
theorem crossing [PreconnectedSpace T] {z : ℝ} {a b : T}
    (ha : |w.read z a| < 1/2) (hb : 1/2 < |w.read z b|) :
    ∃ t, z ∈ Ioo (l t) (h t) ∧
      ∃ r : ℝ, r ∈ Ioo 0 1 ∧ γ z = p t + (r:ℂ)*(q t - p t) := by
  obtain ⟨t,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ a)
    (mem_univ b) (w.continuous_read z).abs.continuousOn
    (show (1/2:ℝ) ∈ Icc |w.read z a| |w.read z b| from ⟨ha.le,hb.le⟩)
  change |w.read z t| = 1/2 at e
  have hz : z ∈ Ioo (l t) (h t) := by
    constructor
    · by_contra! f
      rw [w.read_left f] at e
      exact w.left t e
    · by_contra! f
      rw [w.read_right f] at e
      exact w.right t e
  have cl := Ioo_subset_Icc_self hz
  rw [w.read_mid cl] at e
  obtain ⟨wp,wq⟩ := w.avoids t z cl
  refine ⟨t,hz,half_segment wq wp (w.lift t z cl) ?_⟩
  rcases le_total 0 (w.angle t z) with g|g
  · exact Or.inl ((abs_of_nonneg g).symm.trans e)
  rw [abs_of_nonpos g] at e
  exact Or.inr (by linarith)
end Window
end SquarePeg.Hull
