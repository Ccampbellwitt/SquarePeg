import SquarePeg.ExteriorFlags
import Mathlib.Algebra.Group.Int.Defs

/-!
# Orbit refinement of the exterior crossing count

Use the integer p read at the preceding edge. At a candidate arrow
with lift U let w be the floor of U minus p. A quarter turn on these
integer coordinates exchanges the two values of the selector.
-/
namespace SquarePeg.ExteriorFlags

def Rotates (f : ℤ → ℤ → ℤ) : Prop :=
  ∀ p w, f (w-1) (-p) = 1 - f p w

variable {f : ℤ → ℤ → ℤ}

theorem Rotates.half (h : Rotates f) (p w : ℤ) :
    f (-1-p) (1-w) = f p w := by
  have e := h (w-1) (-p)
  rw [show -p-1 = -1-p by omega, show -(w-1) = 1-w by omega] at e
  rw [e,h p w]
  omega

/-- At a boundary square with labels p,w,v around the root, the
additional carries in the D and B lifts are i,j. -/
def orbit (f : ℤ → ℤ → ℤ) (p w v i j : ℤ) : Arrows :=
  ⟨if p+v = 0 then f w (-p) else 0,
   if p+v = -1 then f p (w+i) else 0,
   if p+v = 0 then f (w+j-1) (-p) else 0⟩

private theorem orbit_at (hf : Rotates f) {a b c d : ℤ} (h : a+b+c+d = 0) :
    evenAt (orbit f d a b 0 0) (orbit f a b c 0 0)
      (orbit f b c d 0 0) (orbit f c d a 0 0) := by
  simp only [evenAt,orbit,add_zero]
  by_cases e : d+b = 0
  · have h₁ := hf d a
    have h₂ := hf a (-d)
    rw [show b = -d by omega,show c = -a by omega]
    rw [show -(-a) = a by omega]
    split_ifs <;> omega
  · by_cases k : d+b = -1
    · have u : f b c = f d a := by
        rw [show b = -1-d by omega,show c = 1-a by omega,hf.half]
      split_ifs <;> omega
    split_ifs <;> omega

theorem orbit_positive (hf : Rotates f) {a b c d : ℤ} (h : a+b+c+d = 0) :
    balanced (orbit f d a b 0 0) (orbit f a b c 0 0)
      (orbit f b c d 0 0) (orbit f c d a 0 0) :=
  ⟨orbit_at hf h, orbit_at hf (by omega), orbit_at hf (by omega), orbit_at hf (by omega)⟩

theorem orbit_mixed (hf : Rotates f) {a b c d : ℤ} (h : a+b+c+d = -1) :
    balanced none (orbit f a b c 1 1) (orbit f b c d 0 1) none := by
  have h₁ (e : a+c = 0) : f b c = f b (-a) := by rw [show c = -a by omega]
  have h₂ (e : a+c = -1) : f c (-b) = f a (b+1) := by
    rw [show c = -1-a by omega, show -b = 1-(b+1) by omega,hf.half]
  unfold balanced
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [evenAt,none,orbit,add_zero,add_sub_cancel_right] <;>
    by_cases e : a+c = 0
  all_goals first
    | have k := h₁ (by omega)
      split_ifs <;> omega
    | by_cases u : a+c = -1
      · have k := h₂ u
        split_ifs <;> omega
      split_ifs <;> omega

theorem orbit_ellipse (hf : Rotates f) :
    let e := orbit f 0 0 0 0 0
    e.next + e.prev = 1 ∧ e.opp = 0 := by
  have h := hf 0 0
  simp [orbit] at h ⊢
  omega

/-- Choose the boundary ray by allowing the first linear form to
vanish, or by allowing the second to vanish. -/
def sector (pick : Bool) (p w : ℤ) : ℤ :=
  let a := p-w+1
  let b := p+w
  if pick then
    if (0 < a ∧ 0 ≤ b) ∨ (a < 0 ∧ b ≤ 0) then 1 else 0
  else
    if (0 ≤ a ∧ 0 < b) ∨ (a ≤ 0 ∧ b < 0) then 1 else 0

theorem sector_rotates (pick : Bool) : Rotates (sector pick) := by
  intro p w
  cases pick <;> simp only [sector,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega

/-- When both acute access integers vanish, p = -1 and w = n+1
for the actual integer cut level n. The two selectors isolate
exactly the levels -1 and 0. -/
theorem sector_levels (pick : Bool) (n : ℤ) :
    sector pick (-1) (n+1) = 1 ↔ n = if pick then 0 else -1 := by
  cases pick <;> simp only [sector,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega

end SquarePeg.ExteriorFlags
