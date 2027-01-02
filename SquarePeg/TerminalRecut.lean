import SquarePeg.TerminalRays

/-!
# Recutting a positive connected end at every incoming parameter

Along a connected family with P < Z approaching the diagonal at s, each
last observer sees a full turn on the corresponding earlier arc. Then P
reaches every parameter in a nonempty interval ending at s. At each such
parameter t we obtain an actual member of the family. Every ray from every
point of its outgoing part (s,Z] meets the incoming subarc [t,s].

Compactness is required only on rows with P = t < s ≤ Z, where the gap
is already bounded below by s - t. Neither a continuous section nor a
unique collapse site is assumed.
-/

noncomputable section
namespace SquarePeg.TerminalRecut
open Set Mirror TerminalRays
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {H : Set X} {P Z : X → ℝ}
    {s t : ℝ} {γ : ℝ → ℂ}

/-- All hypotheses refer to the positive locus. -/
structure End (H : Set X) (P Z : X → ℝ) (s : ℝ) : Prop where
  connected : IsPreconnected H
  first : ContinuousOn P H
  last : ContinuousOn Z H
  order : ∀ x ∈ H, P x < Z x
  near : ∀ a b : ℝ, a < s → s < b → ∃ x ∈ H, a < P x ∧ Z x < b
  compact : ∀ a < s, IsCompact {x ∈ H | P x = a ∧ s ≤ Z x}

/-- A full turn on a genuine subarc. The endpoints need not depend
continuously on the parameter in H. -/
def EarlierTurn (γ : ℝ → ℂ) (a z : ℝ) : Prop :=
  ∃ w : I → ℂ, range w ⊆ γ '' Icc a z ∧
    Clear (fun u => w u - γ z) ∧ 2 * Real.pi ≤ change (fun u => w u - γ z)

theorem EarlierTurn.hit {p z : ℝ} {e : ℂ} (h : EarlierTurn γ p z)
    (ht : t ≤ p) (he : e ≠ 0) : EarlierHit γ e t z := by
  obtain ⟨w, hw, hclear, hturn⟩ := h
  obtain ⟨u, hu⟩ := full_turn_hits_ray he hclear hturn
  obtain ⟨v, hv, heq⟩ := hw (mem_range_self u)
  exact ⟨v, ⟨ht.trans hv.1, hv.2⟩, heq.symm ▸ hu⟩

/-- If the first parameters all stayed on the outgoing side, the
farthest hits in *both* opposite directions would have to be γ(s). -/
theorem End.enters_incoming (h : End H P Z s) (hc : Continuous γ)
    (hturn : ∀ x ∈ H, EarlierTurn γ (P x) (Z x)) :
    ∃ x ∈ H, P x < s := by
  by_contra! hn
  obtain ⟨x, hx, -, -⟩ := h.near (s-1) (s+1) (by linarith) (by linarith)
  have hxs : s < Z x := (hn x hx).trans_lt (h.order x hx)
  have hhit (e : ℂ) (he : e ≠ 0) (y : ℝ) (hy : y ∈ Ioc s (Z x)) :
      EarlierHit γ e s y := by
    obtain ⟨v, hv, -, hvy⟩ := h.near (s-1) y (by linarith) hy.1
    obtain ⟨u, hu, rfl⟩ := h.connected.intermediate_value hv hx h.last
      (show y ∈ Icc (Z v) (Z x) from ⟨hvy.le, hy.2⟩)
    exact (hturn u hu).hit (hn u hu) he
  have hf (e : ℂ) (he : e ≠ 0) : (e * γ (Z x)).re < (e * γ s).re := by
    obtain ⟨u, hu, hu'⟩ := escape_open hc (hhit e he)
      (show Z x ∈ Ioc s (Z x) from ⟨hxs,le_rfl⟩)
    rw [le_antisymm hu.2 hu.1] at hu'
    exact hu'.2
  have h₁ := hf 1 one_ne_zero
  have h₂ := hf (-1) (by simp)
  simp only [one_mul, neg_mul, Complex.neg_re, neg_lt_neg_iff] at h₁ h₂
  exact (not_lt.mpr h₁.le) h₂

/-- Take a smallest last parameter on the cut if the outgoing part
cannot be avoided. The minimum of two scalar slacks forces every
intermediate outgoing mark to occur without crossing back past t. -/
theorem End.cut (h : End H P Z s) {x₀ : X} (hx : x₀ ∈ H)
    (ht : P x₀ < t) (hts : t < s) :
    ∃ x ∈ H, P x = t ∧
      ∀ z ∈ Ioc s (Z x), ∃ v ∈ H, t ≤ P v ∧ Z v = z := by
  obtain ⟨u, hu, htu, -⟩ := h.near t (s+1) hts (by linarith)
  obtain ⟨v, hv, hvt⟩ := h.connected.intermediate_value hx hu h.first
    (show t ∈ Icc (P x₀) (P u) from ⟨ht.le,htu.le⟩)
  by_cases hs : ∃ x ∈ H, P x = t ∧ Z x ≤ s
  · obtain ⟨x, hxh, hxt, hxz⟩ := hs
    exact ⟨x, hxh, hxt, fun z hz => (not_lt.mpr (hz.2.trans hxz) hz.1).elim⟩
  push_neg at hs
  obtain ⟨x, hxh, hm⟩ := (h.compact t hts).exists_isMinOn
    ⟨v,hv,hvt,(hs v hv hvt).le⟩ (h.last.mono (fun _ h => h.1))
  refine ⟨x,hxh.1,hxh.2.1,?_⟩
  intro z hz
  rcases hz.2.eq_or_lt with rfl | hz'
  · exact ⟨x,hxh.1,hxh.2.1.ge,rfl⟩
  let f (w : X) := min (P w - t) (z - Z w)
  have hf : ContinuousOn f H :=
    (h.first.sub continuousOn_const).inf (continuousOn_const.sub h.last)
  obtain ⟨y, hy, hty, hyz⟩ := h.near t z hts hz.1
  have hf₀ : f x₀ < 0 := (min_le_left _ _).trans_lt (sub_neg.mpr ht)
  have hfy : 0 < f y := lt_min (sub_pos.mpr hty) (sub_pos.mpr hyz)
  obtain ⟨w, hw, hwf⟩ := h.connected.intermediate_value hx hy hf
    (show (0 : ℝ) ∈ Icc (f x₀) (f y) from ⟨hf₀.le,hfy.le⟩)
  have hw₁ : t ≤ P w := sub_nonneg.mp (hwf.ge.trans (min_le_left _ _))
  have hw₂ : Z w ≤ z := sub_nonneg.mp (hwf.ge.trans (min_le_right _ _))
  refine ⟨w,hw,hw₁,hw₂.eq_or_lt.resolve_right ?_⟩
  intro hwz
  have hwt : P w = t := le_antisymm (le_of_not_gt fun htw =>
    (not_lt.mpr hwf.le) (lt_min (sub_pos.mpr htw) (sub_pos.mpr hwz))) hw₁
  exact (not_lt.mpr (hm ⟨hw,hwt,(hs w hw hwt).le⟩)) (hwz.trans hz')

/-- One genuine configuration for each late t works simultaneously
for all outgoing observers and all directions. -/
theorem incoming_recut (h : End H P Z s) (hc : Continuous γ)
    (hturn : ∀ x ∈ H, EarlierTurn γ (P x) (Z x)) :
    ∃ a < s, ∀ t ∈ Ioo a s, ∃ x ∈ H, P x = t ∧
      ∀ z ∈ Ioc s (Z x), ∀ e : ℂ, e ≠ 0 →
        ∃ v ∈ Icc t s, Ahead e (γ z) (γ v) := by
  obtain ⟨x₀, hx₀, hx⟩ := h.enters_incoming hc hturn
  refine ⟨P x₀, hx, ?_⟩
  intro t ht
  obtain ⟨x, hxh, hxt, hsweep⟩ := h.cut hx₀ ht.1 ht.2
  refine ⟨x,hxh,hxt,?_⟩
  intro z hz e he
  refine escape_open hc ?_ hz
  intro y hy
  obtain ⟨v, hv, htv, rfl⟩ := hsweep y hy
  exact (hturn v hv).hit htv he

end SquarePeg.TerminalRecut
