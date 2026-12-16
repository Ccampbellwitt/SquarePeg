import SquarePeg.HullWindow
import SquarePeg.HullSupport

/-!
# A supporting parameter keeps its nearest integer

This replaces excision on moving sets of chord contacts. Crossing a
half-integer in the interior of the window would put the supporting
point strictly behind a subarc in its own supporting direction.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology Real AlignedIncidence

variable {T : Type*} [TopologicalSpace T]
  {γ : ℝ → ℂ} {l h : T → ℝ} {p q : T → ℂ} {z : ℝ}

def Locked (r : T → ℝ) : Prop := ∀ t (j : ℤ), |r t - j| ≠ 1/2

theorem Window.locked (w : Window γ l h p q) (sz : Supports γ z)
    (hl : Locked (fun t => w.angle t (l t)))
    (hr : Locked (fun t => w.angle t (h t)))
    (hp : ∀ t, Behind γ univ (p t)) (hq : ∀ t, q t ∈ range γ) :
    Locked (w.read z) := by
  intro t j e
  have hz : z ∈ Ioo (l t) (h t) := by
    constructor
    · by_contra! f
      rw [w.read_left f] at e
      exact hl t j e
    · by_contra! f
      rw [w.read_right f] at e
      exact hr t j e
  have cl := Ioo_subset_Icc_self hz
  rw [w.read_mid cl] at e
  have lift : Circle.exp (2*π*(w.angle t z-j)) = bearing (γ z-p t)/bearing (γ z-q t) := by
    rw [← w.lift t z cl]
    apply Circle.exp_eq_exp.mpr
    refine ⟨-j,?_⟩
    push_cast
    ring
  have half : w.angle t z-j = 1/2 ∨ w.angle t z-j = -1/2 := by
    rcases le_total 0 (w.angle t z-j) with a|a
    · exact Or.inl ((abs_of_nonneg a).symm.trans e)
    rw [abs_of_nonpos a] at e
    exact Or.inr (by linarith)
  obtain ⟨wp,wq⟩ := w.avoids t z cl
  obtain ⟨r,hr',we⟩ := half_segment wq wp lift half
  obtain ⟨v,hv⟩ := hq t
  apply sz.outside (s := univ)
  rw [we,← hv]
  exact (hp _).segment (mem_univ v) hr'

/-- Two actual limiting readings at the same support must round to
the same integer, even when they occur on unrelated sequences. -/
theorem Locked.same [PreconnectedSpace T] {r : T → ℝ} (w : Locked r)
    (cr : Continuous r) {f g : ℕ → T} {a b : ℝ} {i j : ℤ}
    (ra : Tendsto (r ∘ f) atTop (𝓝 a)) (rb : Tendsto (r ∘ g) atTop (𝓝 b))
    (ha : |a-i| < 1/2) (hb : |b-j| < 1/2) : i = j := by
  by_contra ne
  have one : (i:ℝ)+1 ≤ j ∨ (j:ℝ)+1 ≤ i := by
    exact_mod_cast (show i+1 ≤ j ∨ j+1 ≤ i by omega)
  have far : 1/2 < |b-i| := by
    rcases abs_lt.mp hb with ⟨l,u⟩
    rcases one with a|a
    · linarith [le_abs_self (b-i)]
    linarith [neg_le_abs (b-i)]
  obtain ⟨n,hn⟩ := ((ra.sub_const (i:ℝ)).abs.eventually (gt_mem_nhds ha)).exists
  obtain ⟨m,hm⟩ := ((rb.sub_const (i:ℝ)).abs.eventually (lt_mem_nhds far)).exists
  obtain ⟨t,_,eq⟩ := isPreconnected_univ.intermediate_value (mem_univ (f n))
    (mem_univ (g m)) (cr.sub continuous_const).abs.continuousOn
    (show (1/2:ℝ) ∈ Icc |r (f n)-i| |r (g m)-i| from ⟨le_of_lt hn,le_of_lt hm⟩)
  exact w t i eq

end SquarePeg.Hull
