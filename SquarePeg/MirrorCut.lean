import SquarePeg.MirrorLevels

/-!
# Two ordered lists on the physical circle

The integer progression between 0 and 2n gives complementary
pairs on the circle through R,C and the probes. Every other pair
lies beyond the open annulus, with forced intervening returns.
-/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

namespace Reading
variable (d : Reading)

theorem on_cut {s : ℝ} {j : ℤ} (p : 2*d.index s = j) :
    Complex.normSq (d.γ s - center d.R) = radiusSq d.R := by
  have a := ((d.spin_ratio s).mul (d.spin_ratio d.c).star).shift j
  have b := (d.spin_ratio s).star.mul (d.spin_ratio d.c)
  unfold index at p
  rw [show d.φ s + -d.φ d.c - j = -d.φ s + d.φ d.c by linarith] at a
  have g : d.position s = conj (d.position s) := by
    rw [position,map_div₀]
    apply (div_eq_div_iff (d.off _).ne ((map_ne_zero _).mpr (d.off _).ne)).mpr
    exact determine a b (by simp [norm_mul])
  have h := d.chart_inverse g
  rwa [Complex.mul_conj,Complex.ofReal_inj] at h

theorem chosen {n : ℤ} (w : d.φ d.r - d.φ d.c = n) :
    ∃ u v : ℝ → ℝ, StrictAntiOn u levels ∧ StrictMonoOn v levels ∧ ∀ t ∈ levels,
      d.Opposite (u t) (v t) ∧ d.index (u t) = t*n ∧ d.index (v t) = t*n := by
  have p : (n:ℝ) ≠ 0 := w ▸ sub_ne_zero.mpr d.gap
  let f := fun s => d.index s / n
  have h : Continuous f := (d.data.cont.sub continuous_const).div_const _
  have r : f d.r = 1 := by simp [f,index,w,p]
  have q : f (d.r+1) = 1 := by simp [f,index,d.data.per,w,p]
  have c : f d.c = 0 := by simp [f,index]
  obtain ⟨u,hu,mu⟩ := increasing d.data.rc (continuous_const.sub h)
    (show 1 - f d.r = 0 by rw [r,sub_self]) (by simp [c])
  obtain ⟨v,hv,mv⟩ := increasing d.data.short h c q
  have mem {t : ℝ} (l : t ∈ levels) : 1-t ∈ levels := by
    constructor <;> linarith [l.1,l.2]
  refine ⟨fun t => u (1-t),v,fun a i b l z => hu (mem l) (mem i)
    (sub_lt_sub_left z 1),hv,fun t k => ?_⟩
  have a := mu (1-t) (mem k)
  have b := mv t k
  exact ⟨⟨a.1,b.1⟩,(div_eq_iff p).mp (show f (u (1-t)) = t by linarith [a.2]),
    (div_eq_iff p).mp b.2⟩

end Reading
end SquarePeg.Mirror
