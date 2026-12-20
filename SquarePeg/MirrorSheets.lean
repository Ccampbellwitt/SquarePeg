import SquarePeg.MirrorRatio

/-!
# Reflected pairs from disjoint translates

The glide has shift j strictly between −|n| and |n|. The vertical
reflection has twice-axis coordinate k strictly between 0 and 2n
in either order. The two tests use the very same arcs.
-/
noncomputable section
namespace SquarePeg.Mirror
open Set Real
open scoped ComplexConjugate unitInterval

structure Sheets (T : Loop) (n : ℤ) (a : ℝ) : Prop where
  left : T.U 0 = (a:ℂ)*Complex.I
  right : T.U 1 = (n:ℂ) - a*Complex.I
  deck : ∀ k : ℤ, k ≠ 0 → T.Apart k

namespace Sheets

variable {T : Loop} {n : ℤ} {a : ℝ} (d : Sheets T n a)

include d in
theorem vertical (k : ℤ) (h : 0 < k*(2*n-k)) :
    T.Meets (reflect (k:ℝ)) := by
  have x : k ≠ 0 := by rintro rfl; simp at h
  have y : k - 2*n ≠ 0 := by
    intro e
    have w := sub_eq_zero.mp e
    rw [w] at h
    simp at h
  have m : reflect (k:ℝ) (T.U 0) = T.U 0 + (k:ℝ) := by
    rw [d.left,reflect]
    simp
    ring
  have v : reflect (k:ℝ) (T.U 1) = T.U 1 + ((k-2*n:ℤ):ℝ) := by
    rw [d.right,reflect]
    push_cast
    simp
    ring
  have p : reflect (k:ℝ) (T.U 1) ∉ T.trace :=
    v.symm ▸ d.deck _ y _ (T.u 1)
  have q : reflect (k:ℝ) (T.U 0) ∉ T.trace :=
    m.symm ▸ d.deck _ x _ (T.u 0)
  have eq : T.total (reflect (k:ℝ) (T.U 1)) = T.total (reflect (k:ℝ) (T.U 0)) := by
    rw [m,v,(d.deck _ y).vanish (by exact_mod_cast y) _ (T.u 1),
      (d.deck _ x).vanish (by exact_mod_cast x) _ (T.u 0)]
  by_contra no
  have w := T.test (rev_reflect (k:ℝ)) p q p q eq no
  apply T.unequal p q _ _ (by linarith)
  · rw [m,v,d.left,d.right]
    simp
    have z : (0:ℝ) < (k:ℝ)*(2*n-k) := by exact_mod_cast h
    nlinarith
  rw [m,v,d.left,d.right]
  simp
  nlinarith [sq_nonneg a,sq_nonneg ((n:ℝ)-k)]

end Sheets
end SquarePeg.Mirror
