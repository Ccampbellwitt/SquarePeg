import SquarePeg.SixComponent
import SquarePeg.ProtectedMidpoint

/-!
# Chord vectors on the actual trace

The middle chord is the reference. The two complex inputs are the
squares of the other vectors divided by its square. Their lengths
are the true squared length ratios. Equal and opposite such inputs
give four contacts of a genuine square.
-/
noncomputable section
namespace SquarePeg.Six
open Set Exchange AlignedIncidence

def Chord (G : Set ℂ) (m v : ℂ) : Prop :=
  v ≠ 0 ∧ m + v ∈ G ∧ m - v ∈ G

variable {G : Set ℂ} {m p q r : ℂ}

theorem Chord.square (hp : Chord G m p) (hq : Chord G m q) (e : p^2 = -q^2) :
    HasCenteredSquare G := by
  have h : p^2 = (Complex.I*q)^2 := by rw [mul_pow,Complex.I_sq,neg_one_mul,e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with f|f
  · rw [f] at hp
    exact ⟨m,q,hq.1,hq.2.1,hp.2.1,hq.2.2,hp.2.2⟩
  unfold Chord at hp
  rw [f,← sub_eq_add_neg,sub_neg_eq_add] at hp
  exact ⟨m,q,hq.1,hq.2.1,hp.2.2,hq.2.2,hp.2.1⟩

def unit (x : ℂ) := x / (‖x‖ : ℂ)

theorem weight (x : ℂ) : (‖x‖ : ℂ) * unit x = x := by
  by_cases p : x = 0
  · simp [p]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr p))

theorem unit_norm (h : p ≠ 0) : ‖unit p‖ = 1 := by
  rw [unit,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem Chord.single (hp : Chord G m p) (hq : Chord G m q)
    (n : ¬HasCenteredSquare G)
    (e : unit (p^2/q^2) = -1) : ‖p^2/q^2‖ ≠ 1 := by
  intro f
  have h := weight (p^2/q^2)
  rw [e,f,Complex.ofReal_one,one_mul] at h
  apply n (hp.square hq _)
  simpa using (div_eq_iff (pow_ne_zero 2 hq.1)).mp h.symm

theorem Chord.safe (hp : Chord G m p) (hq : Chord G m q) (hr : Chord G m r)
    (n : ¬HasCenteredSquare G) :
    Safe (unit (p^2/q^2)) (unit (r^2/q^2)) ‖p^2/q^2‖ ‖r^2/q^2‖ := by
  have d := pow_ne_zero 2 hq.1
  refine ⟨norm_pos_iff.mpr (div_ne_zero (pow_ne_zero 2 hp.1) d),
    norm_pos_iff.mpr (div_ne_zero (pow_ne_zero 2 hr.1) d),
    hp.single hq n,hr.single hq n,?_⟩
  intro e f
  have h := weight (p^2/q^2)
  rw [e,f,mul_neg,weight,← neg_div] at h
  exact n (hp.square hr ((div_left_inj' d).mp h.symm))

end SquarePeg.Six
