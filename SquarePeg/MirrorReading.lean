import SquarePeg.MirrorSwap

/-!
# Lifting one physical traversal to the plane

The real interval [r,r+1] describes the entire curve starting at R.
The two segments meet only at their common endpoint positions.
-/
noncomputable section
namespace SquarePeg.Mirror
open Set Real Encounter
open scoped ComplexConjugate unitInterval

structure Reading where
  γ : ℝ → ℂ
  r : ℝ
  c : ℝ
  R : ℂ
  φ : ℝ → ℝ
  data : Traversal γ r c R φ
  cg : Continuous γ
  wrap : γ (r+1) = γ r
  inj : ∀ u v, u < v → v < u+1 → γ u ≠ γ v
  unit : ‖R‖ = 1
  ne : R ≠ 1
  gap : φ r ≠ φ c

namespace Reading
variable (d : Reading)

def L (s : ℝ) : ℂ := ⟨d.φ s - d.φ d.c,height d.R (d.γ s)⟩

theorem off (s) : Off d.R (d.γ s) := ⟨(d.data.valid _).1,(d.data.valid _).2.1⟩

theorem cL : Continuous d.L := by
  have c : Continuous (fun s => mob d.R (d.γ s)) :=
    (d.cg.sub continuous_const).div (d.cg.sub continuous_const)
      (fun s => sub_ne_zero.mpr (d.off s).2)
  have a : Continuous (fun s => height d.R (d.γ s)) :=
    c.norm.log (fun s => norm_ne_zero_iff.mpr (d.off s).ne)
  exact Exchange.continuous_complex_pair.comp ((d.data.cont.sub continuous_const).prodMk a)

theorem same {u v : ℝ} (a : u ∈ Icc d.r (d.r+1)) (b : v ∈ Icc d.r (d.r+1))
    (e : d.γ u = d.γ v) : d.φ u = d.φ v := by
  rcases lt_trichotomy u v with h|h|h
  · have le := le_of_not_gt fun k => d.inj _ _ h k e
    rw [show u = d.r by linarith [a.1,b.2],show v = d.r+1 by linarith [a.1,b.2],d.data.per]
  · rw [h]
  have le := le_of_not_gt fun k => d.inj _ _ h k e.symm
  rw [show v = d.r by linarith [b.1,a.2],show u = d.r+1 by linarith [b.1,a.2],d.data.per]

theorem no_deck (u v : ℝ) (a : u ∈ Icc d.r (d.r+1)) (b : v ∈ Icc d.r (d.r+1))
    (k : ℤ) (p : k ≠ 0) : d.L u ≠ d.L v + (k:ℂ) := by
  intro e
  have x := congrArg Complex.re e
  have y := congrArg Complex.im e
  simp only [L,Complex.add_re,Complex.add_im,Complex.intCast_re,Complex.intCast_im,add_zero] at x y
  have h : d.φ u - k = d.φ v := by linarith
  have z := ((d.data.valid u).2.2).shift k
  rw [h] at z
  have m := d.same a b (reconstruct d.ne (d.off u) (d.off v) z (d.data.valid v).2.2 y)
  exact (Int.cast_ne_zero.mpr p : (k:ℝ) ≠ 0) (by linarith)

theorem turn : ∃ n : ℤ, n ≠ 0 ∧ d.φ d.r - d.φ d.c = n := by
  have e := (d.data.valid d.r).2.2
  rw [d.data.atR] at e
  have a := (d.data.valid d.c).2.2
  rw [d.data.atC] at a
  have b : cross P (P*d.R) d.R = cross P (P*d.R) Complex.I :=
    (congrArg (cross P (P*d.R)) (swap_C d.R).symm).trans (swap_cross d.unit _)
  have h := d.off d.c
  rw [d.data.atC] at h
  rw [b] at e
  obtain ⟨n,x⟩ := spin_unique h.ne (spin_mob h e) (spin_mob h a)
  exact ⟨n,fun k => d.gap (sub_eq_zero.mp (by simpa [k] using x)),x⟩

end Reading
end SquarePeg.Mirror
