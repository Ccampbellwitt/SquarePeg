import SquarePeg.ProfileSteps

/-!
# Finite scale inequalities for the heights on the two arms

Starting at a point of positive height, each inward step decreases
the abscissa by more than the current height. The loss in height
is bounded by a height reached strictly inside the original scale
on the opposite arm. Every finite number of steps gives a bound.
-/

noncomputable section
namespace SquarePeg.ProfilePeaks
open Set Real ProfileSteps

variable {A B : Set Point} {R X P Q : ℝ} {a b d c : Point}

def Cap (A : Set Point) (X P : ℝ) : Prop :=
  ∀ a ∈ A, a.1 ≤ X → a.2 ≤ P

theorem inward (e : Step a b d c) (ha : 0 < a.2) :
    b.1 < a.1 ∧ d.1 < a.1 ∧ a.2 < a.1-b.1 ∧ a.2-b.2 < d.2 := by
  have h := e.long
  have k := e.shift₂
  have r := e.diff
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h,k,r,e.high,e.low,ha]

theorem discrete (f : Leads A B R) (hX : X ≤ R) (cap : Cap B X Q) (n : ℕ)
    (a : Point) (ha : a ∈ A) (hx : a.1 ≤ X) (hp : 0 < a.2) :
    (n:ℝ) * a.2 - n * (n-1:ℝ) * Q / 2 < a.1 := by
  induction n generalizing a with
  | zero => simpa using f.pos a ha hp
  | succ n ih =>
    obtain ⟨b,hb,d,hd,c,_,e⟩ := f.next a ha (hx.trans hX) hp
    obtain ⟨lt,dt,loss,drop⟩ := inward e hp
    have t := ih b hb (lt.le.trans hx) e.high
    have small := drop.trans_le (cap d hd (dt.le.trans hx))
    have j := mul_le_mul_of_nonneg_left small.le (Nat.cast_nonneg (α := ℝ) n)
    rw [Nat.cast_succ]
    linarith only [t,loss,j]

/-- The quadratic form retains the first-order correction in Q. -/
theorem quadratic (f : Leads A B R) (hX : X ≤ R) (cap : Cap B X Q)
    (a : Point) (ha : a ∈ A) (hx : a.1 ≤ X) (hp : 0 < a.2) :
    a.2 ^ 2 + Q * a.2 < 2 * Q * a.1 := by
  have pos : 0 < Q := by
    by_contra! neg
    obtain ⟨n,h⟩ := exists_nat_gt (a.1 / a.2)
    have j := (div_lt_iff₀ hp).mp h
    have le := f.pos a ha hp
    have np : 0 < (n:ℝ) := pos_of_mul_pos_left (le.trans j) hp.le
    have nz : 0 < n := by exact_mod_cast np
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast nz
    have term := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg np.le (sub_nonneg.mpr n1)) neg
    linarith only [j,term,discrete f hX cap n a ha hx hp]
  let n := ⌊a.2 / Q⌋₊
  have h := discrete f hX cap (n+1) a ha hx hp
  rw [Nat.cast_succ] at h
  have lo : (n:ℝ) * Q ≤ a.2 := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hp.le pos.le))
  have hi : a.2 < (n+1:ℝ) * Q := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have cross := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le)
  linarith only [cross,mul_lt_mul_of_pos_left h pos]

end SquarePeg.ProfilePeaks
end
