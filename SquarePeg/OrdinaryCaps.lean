import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

/-! Ordinary first-hit cap inequalities force common angular drift.
Angles are measured in degrees. -/
namespace SquarePeg.Exchange
open Set Filter Topology

private theorem drift_up (g : ℕ → ℝ) (h : ∀ n, g n + 315 ≤ g (n+1)) :
    Tendsto g atTop atTop := by
  have bound (n : ℕ) : g 0 + 315 * n ≤ g n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; linarith [h n]
  apply tendsto_atTop.2
  intro y
  obtain ⟨n,hn⟩ := exists_nat_gt ((y - g 0) / 315)
  refine eventually_atTop.2 ⟨n,fun m hm => ?_⟩
  have : (n : ℝ) ≤ m := by exact_mod_cast hm
  linarith [bound m]

private theorem drift_down (g : ℕ → ℝ) (h : ∀ n, g (n+1) + 315 ≤ g n) :
    Tendsto g atTop atBot := by
  apply tendsto_neg_atTop_iff.mp
  apply drift_up
  intro n
  dsimp
  linarith [h n]

/-- Reversed outgoing shifts already differ on one radius pair. -/
theorem reversed_shifts {f e' f' : ℝ} {c d : ℤ}
    (hc : f - 45 + 360*c ∈ Icc f' e')
    (hd : f + 45 + 360*d ∈ Icc (e'-360) f') :
    c = d + 1 ∧ (c ≠ 0 ∨ d ≠ 0) := by
  have h : c = d+1 := by
    rcases lt_trichotomy c (d+1) with h|h|h
    · have : (c:ℝ) ≤ d := by exact_mod_cast (show c ≤ d by omega)
      linarith [hc.1,hd.2]
    · exact h
    have : (d:ℝ)+2 ≤ c := by exact_mod_cast (show d+2 ≤ c by omega)
    linarith [hc.2,hd.1]
  exact ⟨h,by omega⟩

/-- The two G axes alone suffice on the closed right. A zero
correction at each end would shrink the angular gap by at least
90 degrees on every radius step. The terminal lift is based at E. -/
theorem right_corrections (e f : ℕ → ℝ) (d j : ℤ)
    (gap : ∀ n, f n < e n ∧ e n < f n + 360)
    (outgoing : ∀ n, f n + 45 + 360*d ≤ f (n+1))
    (incoming : ∀ n, e (n+1) ≤ e n - 45 + 360*j) :
    d ≠ 0 ∨ j ≠ 0 := by
  by_contra! h
  obtain ⟨rfl,rfl⟩ := h
  norm_num at outgoing incoming
  linarith [(gap 0).2,(gap 4).1, outgoing 0, outgoing 1, outgoing 2, outgoing 3,
    incoming 0, incoming 1, incoming 2, incoming 3]

/-- Ordinary axes: αE and βF are right, βE and αF are left.
The two arm shifts agree, giving common drift when nonzero. -/
theorem ordinary_caps (e f : ℕ → ℝ) (a b c d : ℤ)
    (gap : ∀ n, f n < e n ∧ e n < f n + 360)
    (ha : ∀ n, e n + 45 + 360*a ∈ Icc (e (n+1)-360) (f (n+1)))
    (hb : ∀ n, e n - 45 + 360*b ∈ Icc (f (n+1)) (e (n+1)))
    (hc : ∀ n, f n - 45 + 360*c ∈ Icc (e (n+1)-360) (f (n+1)))
    (hd : ∀ n, f n + 45 + 360*d ∈ Icc (f (n+1)) (e (n+1))) :
    b = a+1 ∧ c = d ∧ b = d ∧
    (∀ n, e (n+1)-e n ∈ Icc (-45+360*(d:ℝ)) (45+360*(d:ℝ))) ∧
    (∀ n, f (n+1)-f n ∈ Icc (-45+360*(d:ℝ)) (45+360*(d:ℝ))) ∧
    (0 < d → Tendsto e atTop atTop ∧ Tendsto f atTop atTop) ∧
    (d < 0 → Tendsto e atTop atBot ∧ Tendsto f atTop atBot) := by
  have hba := (reversed_shifts (hb 0) (ha 0)).1
  have hcd : c = d := by
    rcases lt_trichotomy c d with h|h|h
    · have : (c:ℝ)+1 ≤ d := by exact_mod_cast (show c+1 ≤ d by omega)
      linarith [(hc 0).1,(hd 0).2]
    · exact h
    have : (d:ℝ)+1 ≤ c := by exact_mod_cast (show d+1 ≤ c by omega)
    linarith [(hc 0).2,(hd 0).1]
  have he (n) : e (n+1)-e n ∈ Icc (-45+360*(b:ℝ)) (45+360*(b:ℝ)) := by
    have : (b:ℝ) = (a:ℝ)+1 := by exact_mod_cast hba
    constructor <;> linarith [(ha n).1,(hb n).2]
  subst c
  have hf (n) : f (n+1)-f n ∈ Icc (-45+360*(d:ℝ)) (45+360*(d:ℝ)) := by
    constructor <;> linarith [(hc n).2,(hd n).1]
  have heq : b = d := by
    rcases lt_trichotomy b d with h|h|h
    · have : (b:ℝ)+1 ≤ d := by exact_mod_cast (show b+1 ≤ d by omega)
      linarith [(he 0).2,(he 1).2,(hf 0).1,(hf 1).1,(gap 0).2,(gap 2).1]
    · exact h
    have : (d:ℝ)+1 ≤ b := by exact_mod_cast (show d+1 ≤ b by omega)
    linarith [(he 0).1,(he 1).1,(hf 0).2,(hf 1).2,(gap 0).1,(gap 2).2]
  rw [heq] at he
  refine ⟨hba,rfl,heq,he,hf,?_,?_⟩
  · intro h
    have : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    exact ⟨drift_up e (fun n => by linarith [(he n).1]),
      drift_up f (fun n => by linarith [(hf n).1])⟩
  · intro h
    have : (d:ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
    exact ⟨drift_down e (fun n => by linarith [(he n).2]),
      drift_down f (fun n => by linarith [(hf n).2])⟩

end SquarePeg.Exchange
