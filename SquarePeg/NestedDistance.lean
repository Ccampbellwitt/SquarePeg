import SquarePeg.NestedBarrier
import SquarePeg.JumpDisk

/-! One sign function works for all rays starting on the inner continuum. -/
noncomputable section
namespace SquarePeg.Nested
open Set Exchange
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  {K : Set ℂ} {g : X → ℂ}

theorem distance (k : IsCompact K) (c : IsConnected K) (r : ∀ x ∈ K, 0 ≤ x.re)
    (h : Continuous g) (right : ∀ x, 0 ≤ (g x).re) (w : ∀ x, g x ∉ K)
    {a : X} (m : Wall K (g a)) (n : ℝ) :
    ∃ b : ℝ, 0 < b ∧ n < b ∧ ∃ f : ℂ → ℝ, Continuous f ∧
      (∀ x, f (g x) < 0) ∧ (∀ x, 0 < f (g x + b)) ∧
      ∀ z : ℂ, 0 ≤ z.re → f z = 0 → z ∈ K := by
  obtain ⟨z,t,q⟩ := k.exists_isMaxOn c.nonempty Complex.continuous_re.continuousOn
  let b := max n z.re + 1
  have s : z.re < b := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have p : 0 < b := (r _ t).trans_lt s
  have u (x) : 0 ≤ (g x + (b:ℂ)).re := by
    simpa using add_nonneg (right x) p.le
  have l (x) (y : ℂ) (v : y ∈ K) : y.re < (g x + (b:ℂ)).re := by
    simp only [Complex.add_re,Complex.ofReal_re]
    have j : y.re ≤ z.re := q v
    linarith [right x]
  have miss (x) : g x ∉ fold ⁻¹' K := by simpa [fold_fixed (right x)] using w x
  obtain ⟨f,cf,lo,hi,t₀⟩ := Transport.signed (k.isClosed.preimage fold_cont)
    (miss a) (blocked c k.isClosed r m (w a) (u a) (l a))
  have zero (x : ℂ) (v : 0 ≤ x.re) (e : f x = 0) : x ∈ K := by
    simpa [fold_fixed v] using t₀ x e
  refine ⟨b,p,lt_of_le_of_lt (le_max_left _ _) (lt_add_one _),f,cf,?_,?_,zero⟩
  · have e := SidePasting.fixed_sign isConnected_univ (cf.comp h).continuousOn
      (fun x _ eq => miss x (t₀ _ eq))
    exact fun x => (e.resolve_right (fun l => not_lt.mpr lo (l a (mem_univ _)))) x (mem_univ _)
  have e := SidePasting.fixed_sign isConnected_univ
    (cf.comp (h.add continuous_const)).continuousOn (R := fun x => f (g x + (b:ℂ)))
    (fun x _ eq => lt_irrefl _ (l x _ (zero _ (u x) eq)))
  exact fun x => (e.resolve_left (fun j => not_lt.mpr hi (j a (mem_univ _)))) x (mem_univ _)

end SquarePeg.Nested
