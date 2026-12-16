import SquarePeg.ExteriorOrbit

/-!
# Signed incidence in a single exterior orbit

The factor from rotating the four parameter variables changes sign at
each step. The other sign depends on the parity of the slit label x,
and the preceding arrow has an additional minus sign.
-/
namespace SquarePeg.ExteriorFlags

def Invariant (f : ℤ → ℤ → ℤ) : Prop :=
  ∀ p w, f (w-1) (-p) = f p w

variable {f : ℤ → ℤ → ℤ}

theorem Invariant.half (hf : Invariant f) (p w : ℤ) :
    f (-1-p) (1-w) = f p w := by
  have e := hf (w-1) (-p)
  rw [show -p-1 = -1-p by omega, show -(w-1) = 1-w by omega] at e
  exact e.trans (hf p w)

def signedWeight (f : ℤ → ℤ → ℤ) (x p w : ℤ) : ℤ :=
  if x % 2 = 0 then f p w else -f p w

theorem Invariant.sign (hf : Invariant f) (x : ℤ) :
    Invariant (signedWeight f x) := by
  intro p w
  simp only [signedWeight, hf p w]

theorem signedWeight_step (f : ℤ → ℤ → ℤ) (x p w : ℤ) :
    signedWeight f (x-1) p w = -signedWeight f x p w := by
  unfold signedWeight
  split_ifs <;> omega

/-- The two carries are precisely those of the unsigned chart. -/
def signedOrbit (f : ℤ → ℤ → ℤ) (x p w v i j : ℤ) : Arrows :=
  let a := orbit (signedWeight f x) p w v i j
  ⟨a.next, a.opp, -a.prev⟩

/-- Express incoming weights in the orientation of the current root. -/
def signedAt (a b c d : Arrows) : Prop :=
  a.next + a.opp + a.prev = -b.prev + c.opp - d.next

def signedBalanced (a b c d : Arrows) : Prop :=
  signedAt a b c d ∧ signedAt b c d a ∧ signedAt c d a b ∧ signedAt d a b c

private theorem signed_at (hf : Invariant f) {a b c d x y : ℤ}
    (h : a+b+c+d = 0) (hy : y = x-(d+b)) :
    signedAt (signedOrbit f x d a b 0 0) (signedOrbit f y a b c 0 0)
      (signedOrbit f x b c d 0 0) (signedOrbit f y c d a 0 0) := by
  simp only [signedAt,signedOrbit,orbit,add_zero]
  by_cases e : d+b = 0
  · have h₁ := hf.sign x d a
    have h₂ := hf.sign x a (-d)
    rw [show b = -d by omega, show c = -a by omega, show y = x by omega]
    rw [show -(-a) = a by omega]
    split_ifs <;> omega
  · by_cases k : d+b = -1
    · have u : signedWeight f x b c = signedWeight f x d a := by
        rw [show b = -1-d by omega,show c = 1-a by omega,(hf.sign x).half]
      split_ifs <;> omega
    split_ifs <;> omega

/-- In positive order x' = -y = x-t and the labels repeat after two steps. -/
theorem signed_positive (hf : Invariant f) {a b c d x y : ℤ}
    (h : a+b+c+d = 0) (hy : y = x-(d+b)) :
    signedBalanced (signedOrbit f x d a b 0 0) (signedOrbit f y a b c 0 0)
      (signedOrbit f x b c d 0 0) (signedOrbit f y c d a 0 0) :=
  ⟨signed_at hf h hy, signed_at hf (by omega) (by omega),
    signed_at hf (by omega) (by omega), signed_at hf (by omega) (by omega)⟩

/-- For parameter order 0,2,1,3 the two surviving roots obey x' = x-t-1. -/
theorem signed_mixed (hf : Invariant f) {a b c d x y : ℤ}
    (h : a+b+c+d = -1) (hy : y = x-(a+c)-1) :
    signedBalanced none (signedOrbit f x a b c 1 1)
      (signedOrbit f y b c d 0 1) none := by
  have h₁ (e : a+c = 0) : signedWeight f y b c = -signedWeight f x b (-a) := by
    rw [show c = -a by omega, show y = x-1 by omega, signedWeight_step]
  have h₂ (e : a+c = -1) : signedWeight f y c (-b) = signedWeight f x a (b+1) := by
    rw [show y = x by omega,show c = -1-a by omega,show -b = 1-(b+1) by omega,
      (hf.sign x).half]
  unfold signedBalanced
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [signedAt,none,signedOrbit,orbit,add_zero,add_sub_cancel_right] <;>
    by_cases e : a+c = 0
  all_goals first
    | have k := h₁ (by omega)
      split_ifs <;> omega
    | by_cases u : a+c = -1
      · have k := h₂ u
        split_ifs <;> omega
      split_ifs <;> omega

theorem signed_reversed : signedBalanced none none none none := by
  simp [signedBalanced,signedAt,none]

/-- At the ellipse the next and previous arrows have opposite weights.
In the backwards list these occur at root 3 and roots 1,2,3 respectively. -/
theorem signed_ellipse (hf : Invariant f) :
    let e := signedOrbit f 0 0 0 0 0 0
    e.next + e.prev = 0 ∧ e.opp = 0 ∧
    -e.next - e.prev + e.prev - e.prev = 0 := by
  have h := hf.sign 0 0 0
  simp [signedOrbit,orbit] at h ⊢
  omega

end SquarePeg.ExteriorFlags
