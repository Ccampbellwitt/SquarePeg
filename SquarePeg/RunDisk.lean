import SquarePeg.RunGauge
import Mathlib.Analysis.NormedSpace.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology

/-! A radial tangency forces a single weak sign of the prediction on a slice. -/
namespace SquarePeg.Run
open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
variable {ρ : E → ℝ} {γ : ℝ → E}

/-- A compact injective chart and a radial minimum exclude any zeros of
the defining function on the inward side near the actual mark. -/
theorem inward_clear {S : Set ℝ} (hc : Continuous γ) (hs : IsCompact S)
    (hi : InjOn γ S) {g : ℝ} (hg : g ∈ S) {B : E}
    (hz : ∀ᶠ z in 𝓝 (γ g), ρ z = 0 → z ∈ γ '' S)
    (hm : IsLocalMin (fun t => dist (γ t) B) g) :
    ∀ᶠ z in 𝓝 (γ g), dist z B < dist (γ g) B → ρ z ≠ 0 := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (show {t | dist (γ g) B ≤ dist (γ t) B} ∈ 𝓝 g from hm)
  have hclosed := ((hs.diff (isOpen_ball (x := g) (ε := r))).image hc).isClosed
  have hout : γ g ∈ (γ '' (S \ ball g r))ᶜ := by
    rintro ⟨u,hu,he⟩
    exact hu.2 ((hi hu.1 hg he).symm ▸ mem_ball_self hr)
  filter_upwards [hz, hclosed.isOpen_compl.mem_nhds hout] with z h₁ h₂
  intro hlt he
  obtain ⟨t,ht,rfl⟩ := h₁ he
  have hm' : t ∈ ball g r := by
    by_contra h
    exact h₂ ⟨t,⟨ht,h⟩,rfl⟩
  exact not_le_of_gt hlt (hsub hm')

variable [NormedSpace ℝ E]

/-- The open lens has a single strict sign. Its closure therefore has
a single weak sign. No smoothness is required. -/
theorem disk_sign (hρ : Continuous ρ) {X B : E} (hne : X ≠ B)
    (h : ∀ᶠ z in 𝓝 X, dist z B < dist X B → ρ z ≠ 0) :
    (∀ᶠ z in 𝓝 X, dist z B ≤ dist X B → 0 ≤ ρ z) ∨
    (∀ᶠ z in 𝓝 X, dist z B ≤ dist X B → ρ z ≤ 0) := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  let V := ball X r ∩ ball B (dist X B)
  have hc : IsPreconnected V :=
    ((convex_ball X r).inter (convex_ball B (dist X B))).isPreconnected
  have hu : V ⊆ {z | ρ z < 0} ∪ {z | 0 < ρ z} := by
    intro z hz
    exact lt_or_gt_of_ne (hsub hz.1 hz.2)
  have hd : Disjoint {z | ρ z < 0} {z | 0 < ρ z} :=
    Set.disjoint_left.mpr fun z hx hy => not_lt_of_ge (show ρ z ≤ 0 from le_of_lt hx) hy
  have hh : ∀ᶠ z in 𝓝 X, dist z B ≤ dist X B → z ∈ closure V := by
    filter_upwards [ball_mem_nhds X hr] with z hz
    intro hle
    apply isOpen_ball.inter_closure
    exact ⟨hz, by rw [closure_ball B (dist_ne_zero.mpr hne)]; exact hle⟩
  rcases hc.subset_or_subset (isOpen_lt hρ continuous_const)
      (isOpen_lt continuous_const hρ) hd hu with hneg|hpos
  · right
    have hcl : closure V ⊆ {z | ρ z ≤ 0} :=
      closure_minimal (fun z hz => show ρ z ≤ 0 from le_of_lt (hneg hz)) (isClosed_le hρ continuous_const)
    exact hh.mono (fun _ hz hle => hcl (hz hle))
  · left
    have hcl : closure V ⊆ {z | 0 ≤ ρ z} :=
      closure_minimal (fun z hz => show 0 ≤ ρ z from le_of_lt (hpos hz)) (isClosed_le continuous_const hρ)
    exact hh.mono (fun _ hz hle => hcl (hz hle))

/-- On a fixed-center slice, assume a prediction F with radius a fixed
positive multiple of the variable mark's radius. A matched pair of
extrema makes a sign-changing contact impossible on that slice. -/
theorem slice_sign {S : Set ℝ} (hc : Continuous γ) (hs : IsCompact S)
    (hi : InjOn γ S) {g a : ℝ} (hg : g ∈ S) {B : E}
    (hρ : Continuous ρ) (hne : γ g ≠ B)
    (hz : ∀ᶠ z in 𝓝 (γ g), ρ z = 0 → z ∈ γ '' S)
    (hm : IsLocalMin (fun t => dist (γ t) B) g)
    (ha : IsLocalMax (fun t => dist (γ t) B) a)
    {F : ℝ → E} (hf : ContinuousAt F a) (hh : F a = γ g)
    {k : ℝ} (hk : 0 < k) (hr : ∀ t, dist (F t) B = k * dist (γ t) B) :
    (∀ᶠ t in 𝓝 a, 0 ≤ ρ (F t)) ∨ (∀ᶠ t in 𝓝 a, ρ (F t) ≤ 0) := by
  have hft : Tendsto F (𝓝 a) (𝓝 (γ g)) := hh ▸ hf
  have hle : ∀ᶠ t in 𝓝 a, dist (F t) B ≤ dist (γ g) B := by
    change ∀ᶠ t in 𝓝 a, dist (γ t) B ≤ dist (γ a) B at ha
    filter_upwards [ha] with t ht
    rw [← hh,hr,hr]
    exact mul_le_mul_of_nonneg_left ht hk.le
  rcases disk_sign hρ hne (inward_clear hc hs hi hg hz hm) with hp|hn
  · exact Or.inl (hle.mp (hft.eventually hp))
  · exact Or.inr (hle.mp (hft.eventually hn))

/-- Select the nonnegative chart on the inward side. Off the zero set
this is just the ordinary positive-side test. -/
def Inward (ρ : E → ℝ) (B X : E) : Prop :=
  ∀ᶠ z in 𝓝 X, dist z B ≤ dist X B → 0 ≤ ρ z

omit [NormedSpace ℝ E] in
theorem inward_off (hρ : Continuous ρ) {X B : E} (hne : ρ X ≠ 0) :
    Inward ρ B X ↔ 0 < ρ X := by
  constructor
  · intro h
    exact lt_of_le_of_ne (h.self_of_nhds le_rfl) (Ne.symm hne)
  · intro h
    exact (continuousAt_const.eventually_lt hρ.continuousAt h).mono fun _ hz _ => hz.le

/-- The chosen bit is stable at every nearby point of the closed disk,
including other zeros arbitrarily near X. -/
theorem inward_stable (hρ : Continuous ρ) {X B : E} (hne : X ≠ B)
    (h : ∀ᶠ z in 𝓝 X, dist z B < dist X B → ρ z ≠ 0) :
    ∀ᶠ Y in 𝓝 X, dist Y B ≤ dist X B → (Inward ρ B Y ↔ Inward ρ B X) := by
  by_cases hi : Inward ρ B X
  · filter_upwards [eventually_eventually_nhds.mpr hi] with Y hY
    exact fun hle => iff_of_true (hY.mono fun _ hz ht => hz (ht.trans hle)) hi
  have hn := (disk_sign hρ hne h).resolve_left hi
  filter_upwards [eventually_eventually_nhds.mpr h, eventually_eventually_nhds.mpr hn,
    isOpen_ne.mem_nhds hne] with Y hz hn' hne'
  intro hle
  refine iff_of_false ?_ hi
  intro hy
  have hy' : Y ∈ closure (ball B (dist Y B)) := by
    rw [closure_ball B (dist_ne_zero.mpr hne')]
    exact mem_closedBall.mpr le_rfl
  obtain ⟨z,hem,hz'⟩ := (mem_closure_iff_frequently.mp hy').and_eventually
    (hz.and (hn'.and hy)) |>.exists
  have hlt : dist z B < dist Y B := hem
  exact hz'.1 (hlt.trans_le hle)
    (le_antisymm (hz'.2.1 (hlt.le.trans hle)) (hz'.2.2 hlt.le))

end SquarePeg.Run
