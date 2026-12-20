import SquarePeg.NestedParents

/-! A retraction onto either half of the open strip, preserving the parameter gap. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

variable {p q : Plane} {j : Test} {S : Set Plane}

def offset (j : Test) (d e : ℝ) (p : Plane) :=
  e * max 0 (-(e * (base j p - d)))

def clamp (j : Test) (d e : ℝ) (p : Plane) : Plane :=
  (p.1 + offset j d e p, p.2 + offset j d e p)

theorem clamp_cont (j : Test) (d e : ℝ) : Continuous (clamp j d e) := by
  have c : Continuous (offset j d e) :=
    continuous_const.mul (continuous_const.max
      (continuous_const.mul ((base_cont j).sub continuous_const)).neg)
  exact (continuous_fst.add c).prodMk (continuous_snd.add c)

theorem clamp_mem (j : Test) (d e : ℝ) (m : p ∈ band 1) :
    clamp j d e p ∈ band 1 := by
  simpa [clamp,band] using m

theorem clamp_eq (m : p ∈ half (base j) d e) : clamp j d e p = p := by
  have l : 0 ≤ e * (base j p - d) := m
  simp [clamp,offset,max_eq_left (neg_nonpos.mpr l)]

theorem clamp_half (j : Test) (d : ℝ) (g : e = 1 ∨ e = -1) (p : Plane) :
    clamp j d e p ∈ half (base j) d e := by
  have k : base j (clamp j d e p) = base j p + offset j d e p := by
    unfold base clamp
    split <;> ring
  change 0 ≤ e * (base j (clamp j d e p) - d)
  rw [k,offset]
  have w := le_max_right (0:ℝ) (-(e * (base j p - d)))
  rcases g with rfl | rfl <;> linarith

theorem clamp_edge (h : Joined j a p q d S) (e : ℝ) (x : I) :
    clamp j d e (Path.segment p q x) = Path.segment p q x :=
  clamp_eq (by simp only [half,mem_setOf_eq,h.constant,sub_self,mul_zero,le_refl])

end SquarePeg.Nested
