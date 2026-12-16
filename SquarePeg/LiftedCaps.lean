import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

/-! Lifted first-hit cap inequalities force common angular drift.
Angles are measured in degrees. -/
namespace SquarePeg.Exchange
open Set Filter Topology

private theorem drift_up (g : ℕ → ℝ) (h : ∀ n, g n + 45 ≤ g (n+1)) :
    Tendsto g atTop atTop := by
  have bound (n : ℕ) : g 0 + 45 * n ≤ g n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; linarith [h n]
  apply tendsto_atTop.2
  intro y
  obtain ⟨n,hn⟩ := exists_nat_gt ((y - g 0) / 45)
  refine eventually_atTop.2 ⟨n,fun m hm => ?_⟩
  have : (n : ℝ) ≤ m := by exact_mod_cast hm
  linarith [bound m]

private theorem drift_down (g : ℕ → ℝ) (h : ∀ n, g (n+1) + 45 ≤ g n) :
    Tendsto g atTop atBot := by
  apply tendsto_neg_atTop_iff.mp
  apply drift_up
  intro n
  dsimp
  linarith [h n]

/-- At the next radius the left cap has lifts from f to e, the right
cap from e−360 to f. The four shifted directions are αE, βE, βF, αF.
No continuity of the first-hit times is used. -/
theorem lifted_caps (e f : ℕ → ℝ) (a b c d : ℤ)
    (gap : ∀ n, f n < e n ∧ e n < f n + 360)
    (ea : ∀ n, e n + 45 + 360 * a ∈ Icc (f (n+1)) (e (n+1)))
    (eb : ∀ n, e n - 45 + 360 * b ∈ Icc (e (n+1) - 360) (f (n+1)))
    (fc : ∀ n, f n - 45 + 360 * c ∈ Icc (f (n+1)) (e (n+1)))
    (fd : ∀ n, f n + 45 + 360 * d ∈ Icc (e (n+1) - 360) (f (n+1))) :
    a = b ∧ c = d + 1 ∧ a = d ∧
    (0 ≤ a → Tendsto e atTop atTop ∧ Tendsto f atTop atTop) ∧
    (a < 0 → Tendsto e atTop atBot ∧ Tendsto f atTop atBot) := by
  have ha : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have : (a:ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
      linarith [(ea 0).1, (eb 0).2]
    · exact h
    have : (b:ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    linarith [(ea 0).2, (eb 0).1]
  have hc : c = d + 1 := by
    rcases lt_trichotomy c (d+1) with h|h|h
    · have : (c:ℝ) ≤ d := by exact_mod_cast (show c ≤ d by omega)
      linarith [(fc 0).1, (fd 0).2]
    · exact h
    have : (d:ℝ) + 2 ≤ c := by exact_mod_cast (show d + 2 ≤ c by omega)
    linarith [(fc 0).2, (fd 0).1]
  subst b
  subst c
  have upper (n : ℕ) : f (n+1) ≤ f n + 315 + 360 * d := by
    have h := (fc n).1
    push_cast at h
    linarith
  have had : a = d := by
    rcases lt_trichotomy a d with h|h|h
    · have h1 : (a:ℝ) + 1 ≤ d := by exact_mod_cast (show a + 1 ≤ d by omega)
      have step (n : ℕ) : e (n+1) - f (n+1) ≤ e n - f n - 90 := by
        linarith [(eb n).1, (fd n).2]
      linarith only [step 0,step 1,step 2,step 3,(gap 0).2,(gap 4).1]
    · exact h
    have h1 : (d:ℝ) + 1 ≤ a := by exact_mod_cast (show d + 1 ≤ a by omega)
    have step (n : ℕ) : e n - f n + 90 ≤ e (n+1) - f (n+1) := by
      linarith [(ea n).2, upper n]
    linarith only [step 0,step 1,step 2,step 3,(gap 0).1,(gap 4).2]
  refine ⟨rfl,rfl,had,?_,?_⟩
  · intro h
    have hn : (0:ℝ) ≤ a := by exact_mod_cast h
    have he : (a:ℝ) = d := by exact_mod_cast had
    exact ⟨drift_up e (fun n => by linarith [(ea n).2]),
      drift_up f (fun n => by linarith [(fd n).2])⟩
  · intro h
    have hn : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have he : (a:ℝ) = d := by exact_mod_cast had
    exact ⟨drift_down e (fun n => by linarith [(eb n).1]),
      drift_down f (fun n => by linarith [upper n])⟩

/-- A continuous polar angle with divergent samples at times shrinking
to zero realizes every ray in each punctured initial segment. -/
theorem recurring_ray {T : ℝ} (z : ℝ → ℂ) (θ : ℝ → ℝ)
    (hc : ContinuousOn θ (Ioc 0 T))
    (hz : ∀ t ∈ Ioc 0 T, z t ≠ 0)
    (harg : ∀ t ∈ Ioc 0 T, z t =
      (‖z t‖ : ℂ) * (Circle.exp (θ t / 360 * (2 * Real.pi)) : ℂ))
    (u : ℕ → ℝ) (hu : ∀ n, u n ∈ Ioc 0 T) (ht : Tendsto u atTop (𝓝 0))
    (hd : Tendsto (θ ∘ u) atTop atTop ∨ Tendsto (θ ∘ u) atTop atBot)
    (v : Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, ∃ a : ℝ, 0 < a ∧ z t = (a : ℂ) * (v : ℂ) := by
  let b := Complex.arg (v : ℂ) / (2 * Real.pi)
  have near : ∀ᶠ n in atTop, u n < ε := ht.eventually (gt_mem_nhds hε)
  obtain ⟨m,hm⟩ := near.exists
  let J := Ioc 0 T ∩ Ioo 0 ε
  have hJ : IsPreconnected J := (ordConnected_Ioc.inter ordConnected_Ioo).isPreconnected
  have mem (n) (h : u n < ε) : u n ∈ J := ⟨hu n,(hu n).1,h⟩
  have hh : ∃ k : ℤ, 360 * (b + k) ∈ θ '' J := by
    rcases hd with h|h
    · obtain ⟨k,hk⟩ := exists_int_gt (θ (u m) / 360 - b)
      obtain ⟨n,hn,hb⟩ := (near.and (tendsto_atTop.1 h (360 * (b + k)))).exists
      exact ⟨k,hJ.intermediate_value (mem m hm) (mem n hn)
        (hc.mono inter_subset_left) ⟨by linarith, hb⟩⟩
    · obtain ⟨k,hk⟩ := exists_int_lt (θ (u m) / 360 - b)
      obtain ⟨n,hn,hb⟩ := (near.and (tendsto_atBot.1 h (360 * (b + k)))).exists
      exact ⟨k,hJ.intermediate_value (mem n hn) (mem m hm)
        (hc.mono inter_subset_left) ⟨hb, by linarith⟩⟩
  obtain ⟨k,t,ht',he⟩ := hh
  refine ⟨t,ht'.2,‖z t‖,norm_pos_iff.mpr (hz t ht'.1),?_⟩
  have heq : Circle.exp (θ t / 360 * (2 * Real.pi)) = v := by
    apply Eq.trans _ (Circle.exp_arg v)
    apply Circle.exp_eq_exp.mpr
    refine ⟨k,?_⟩
    rw [he, mul_div_cancel_left₀ _ (by norm_num : (360:ℝ) ≠ 0), add_mul]
    unfold b
    rw [div_mul_cancel₀ _ (by positivity : (2:ℝ) * Real.pi ≠ 0)]
  exact (harg t ht'.1).trans (by rw [heq])

end SquarePeg.Exchange
