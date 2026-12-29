import SquarePeg.RayTriangle

/-! # Record steps in a chain of three-contact squares

Indices in the one-sided sequence increase toward the cusp. Thus the
predecessor of an outward step at n is the step at n+1. -/
noncomputable section
namespace SquarePeg.CuspChain
open Filter Topology RayTriangle

/-- The change in step gives the discrepancy between the previous
genuine contact and the next missing corner. -/
theorem contact_identity {x v w : ℂ} {σ : ℝ} (sign : σ^2 = 1) :
    let Z := x + (σ:ℂ)*Complex.I*w
    let W := x + (σ:ℂ)*Complex.I*v
    let Y := W + v
    W-Z = (σ:ℂ)*Complex.I*(v-w) ∧
      2*σ*area (Y-Z) (W-Z) = ‖v‖^2 - ‖w‖^2 + ‖v-w‖^2 := by
  dsimp only
  constructor
  · ring
  simp [area,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linear_combination (2*v.re*(v.re-w.re) + 2*v.im*(v.im-w.im)) * sign

/-- A positive ratio at some sufficiently late index is attained
as a maximum on the entire tail. -/
theorem positive_record {f : ℕ → ℝ} (lim : Tendsto f atTop (𝓝 0))
    (pos : ∀ N, ∃ n ≥ N, 0 < f n) (N : ℕ) :
    ∃ n ≥ N, 0 < f n ∧ ∀ j ≥ N, f j ≤ f n := by
  obtain ⟨i,hi,fi⟩ := pos N
  obtain ⟨M,m⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds fi))
  have small : i < M := lt_of_not_ge fun h => (lt_irrefl _ (m i h))
  obtain ⟨n,hn,maxn⟩ := Finset.exists_max_image (Finset.Icc N M) f
    ⟨i,Finset.mem_Icc.mpr ⟨hi,small.le⟩⟩
  have best := maxn i (Finset.mem_Icc.mpr ⟨hi,small.le⟩)
  refine ⟨n,(Finset.mem_Icc.mp hn).1,fi.trans_le best,fun j hj => ?_⟩
  rcases le_total j M with low|high
  · exact maxn j (Finset.mem_Icc.mpr ⟨hj,low⟩)
  exact (m j high).le.trans best

theorem step_growth {t h k : ℝ} (tp : 0 < t) (prev : 0 < t-h)
    (record : k / (t-h) ≤ h/t) : h^2/t ≤ h-k := by
  rw [div_le_div_iff₀ prev tp] at record
  rw [div_le_iff₀ tp]
  linarith

/-- The depth sequence need not be monotone. Arbitrarily late steps
gain at least the squared step divided by the current depth. -/
theorem cusp_records {t : ℕ → ℝ} (tp : ∀ n, 0 < t n)
    (zero : Tendsto t atTop (𝓝 0))
    (thin : Tendsto (fun n => (t n - t (n+1))/t n) atTop (𝓝 0)) (N : ℕ) :
    ∃ n ≥ N, 0 < t n - t (n+1) ∧
      (t n - t (n+1))^2 / t n ≤ (t n - t (n+1)) - (t (n+1) - t (n+2)) := by
  have pos (j : ℕ) : ∃ n ≥ j, 0 < (t n - t (n+1))/t n := by
    by_contra! bad
    have grow (k) (hk : j ≤ k) : t k ≤ t (k+1) :=
      sub_nonpos.mp (by simpa using (div_le_iff₀ (tp k)).mp (bad k hk))
    have lower (k) (hk : j ≤ k) : t j ≤ t k := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (grow k hk)
    obtain ⟨M,m⟩ := eventually_atTop.1 (zero.eventually (gt_mem_nhds (tp j)))
    exact not_le.mpr (m (max j M) (le_max_right _ _)) (lower _ (le_max_left _ _))
  obtain ⟨n,hn,p,best⟩ := positive_record thin pos N
  change 0 < (t n - t (n+1))/t n at p
  refine ⟨n,hn,(by simpa using (lt_div_iff₀ (tp n)).mp p),?_⟩
  apply step_growth (tp n)
  · rw [sub_sub_cancel]
    exact tp _
  rw [sub_sub_cancel]
  exact best (n+1) (by omega)

/-- The strict interior contact exceeds the admissible oscillation
even when the bound holds with equality. -/
theorem no_record_in_band {t h k G M y z : ℝ} (tp : 0 < t) (gp : 0 < G)
    (step : G ≤ h) (rec : h^2/t ≤ h-k)
    (exit : z+(h-k) < y) (osc : |y-z| ≤ M) (budget : M ≤ G^2/t) : False := by
  have comp := div_le_div_of_nonneg_right (pow_le_pow_left₀ gp.le step 2) tp.le
  linarith [(abs_le.mp osc).2]

end SquarePeg.CuspChain
