import SquarePeg.MirrorCut

/-!
# Alternations on one circle

Starting at C and reading toward R along either side, the first,
third and all odd hits are strictly beyond radius √2. The even
ones return strictly inside that radius.
-/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

namespace Reading
variable (d : Reading)

def Hit (k : ℕ) (s : ℝ) :=
  Complex.normSq (d.γ s - center d.R) = radiusSq d.R ∧
    (Even k → ‖d.γ s‖^2 < 2) ∧ (Odd k → 2 < ‖d.γ s‖^2)

theorem hit {s : ℝ} {k : ℕ}
    (h : 2 * d.index s = k ∨ 2 * d.index s = -(k:ℝ)) : d.Hit k s := by
  constructor
  · rcases h with a|a
    · exact d.on_cut (j := k) (by simpa using a)
    exact d.on_cut (j := -(k:ℤ)) (by simpa using a)
  constructor
  · rintro ⟨m,rfl⟩
    push_cast at h
    rcases h with a|a
    · exact d.inside (k := m) (by push_cast; linarith)
    exact d.inside (k := -(m:ℤ)) (by push_cast; linarith)
  rintro ⟨m,rfl⟩
  push_cast at h
  rcases h with a|a
  · exact d.outside (k := m) (by push_cast; linarith)
  exact d.outside (k := -(m:ℤ)-1) (by push_cast; linarith)

theorem alternating {n : ℤ} (w : d.φ d.r - d.φ d.c = n) :
    ∃ U V : ℕ → ℝ, StrictAntiOn U (Ioo 0 (2*n.natAbs)) ∧
      StrictMonoOn V (Ioo 0 (2*n.natAbs)) ∧
      ∀ k ∈ Ioo 0 (2*n.natAbs), d.Opposite (U k) (V k) ∧ d.Hit k (U k) ∧ d.Hit k (V k) := by
  have p : (n:ℝ) ≠ 0 := w ▸ sub_ne_zero.mpr d.gap
  have t : 0 < 2*|(n:ℝ)| := by positivity
  let f := fun k : ℕ => (k:ℝ) / (2*|(n:ℝ)|)
  have mf : StrictMono f := fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) t
  have mem {k} (l : k ∈ Ioo 0 (2*n.natAbs)) : f k ∈ levels := by
    have a := l.1
    have b : (k:ℝ) < 2*(n.natAbs:ℝ) := by exact_mod_cast l.2
    rw [Int.cast_natAbs,Int.cast_abs] at b
    exact ⟨div_pos (by exact_mod_cast a) t,(div_lt_one t).mpr b⟩
  obtain ⟨u,v,a,b,c⟩ := d.chosen w
  refine ⟨u ∘ f,v ∘ f,fun _ i _ j h => a (mem i) (mem j) (mf h),
    fun _ i _ j h => b (mem i) (mem j) (mf h),fun k hk => ?_⟩
  obtain ⟨x,l,r⟩ := c _ (mem hk)
  have e : 2 * (f k * n) = k ∨ 2 * (f k * n) = -(k:ℝ) := by
    rcases lt_or_gt_of_ne p with h|h
    · right
      unfold f
      rw [abs_of_neg h]
      field_simp; ring
    left
    unfold f
    rw [abs_of_pos h]
    field_simp; ring
  exact ⟨x,d.hit (by rw [Function.comp_apply,l]; exact e),
    d.hit (by rw [Function.comp_apply,r]; exact e)⟩

end Reading
end SquarePeg.Mirror
