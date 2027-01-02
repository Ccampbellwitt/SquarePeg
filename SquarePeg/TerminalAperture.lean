import SquarePeg.TerminalRecut
import SquarePeg.MedialContact

/-!
# No right-angle tail on either end

A nonzero arc-plus-chord winding of either sign suffices for a recut by
linear heights. For every late incoming parameter t, the entire selected
arc through the last observer fits the incoming support bounds. If the
configuration subtends a nonacute angle at its first point, two actual
points of the incoming arm subtend a strictly obtuse angle there. No
monotonicity of radius, argument or the configuration parameters is used.
-/

noncomputable section
namespace SquarePeg.TerminalAperture
open Set Mirror TerminalSweep TerminalRecut
open scoped unitInterval ComplexConjugate

variable {X : Type*} [TopologicalSpace X] {H : Set X} {P Z : X → ℝ}
    {s t z : ℝ} {γ : ℝ → ℂ}

/-- Nonzero winding on a closed subarc of the prefix, about the last mark.
The closing piece is the straight chord and either orientation is allowed. -/
def PrefixLabel (hc : Continuous γ) (p z : ℝ) : Prop :=
  ∃ u ∈ Icc p z, ∃ v ∈ Icc p z,
    (∀ r : I, arcChord hc u v r ≠ γ z) ∧
    change (fun r => arcChord hc u v r - γ z) ≠ 0

theorem PrefixLabel.drop {hc : Continuous γ} (h : PrefixLabel hc t z)
    {e : ℂ} (he : e ≠ 0) :
    ∃ v ∈ Icc t z, height e (γ v) < height e (γ z) := by
  obtain ⟨u,hu,v,hv,ha,hn⟩ := h
  by_contra! hmin
  apply hn
  apply SupportLabel.support_label_eq_zero he (arcChord hc u v).continuous
    (by rw [Path.target, Path.source]) ha
  intro r
  rw [mul_sub, Complex.sub_im, sub_nonneg]
  exact arcChord_halfplane hc hu hv hmin r

/-- A strict drop available at each point of an outgoing interval
pushes the minimum back into the incoming interval. -/
theorem prefix_minimum {f : ℝ → ℝ} (hf : Continuous f) (ht : t ≤ s)
    (hz : s < z) (hd : ∀ y ∈ Ioc s z, ∃ v ∈ Icc t y, f v < f y) :
    ∃ v ∈ Icc t s, f v < f z := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (ht.trans hz.le)) hf.continuousOn
  obtain ⟨u,hu,hu'⟩ := hd z ⟨hz,le_rfl⟩
  refine ⟨v,⟨hv.1,?_⟩,(hm hu).trans_lt hu'⟩
  by_contra! hvs
  obtain ⟨w,hw,hw'⟩ := hd v ⟨hvs,hv.2⟩
  exact (not_lt.mpr (hm ⟨hw.1,hw.2.trans hv.2⟩)) hw'

/-- The start must enter the incoming arm for either winding sign. -/
theorem enters_incoming (h : End H P Z s) {hc : Continuous γ}
    (hl : ∀ x ∈ H, PrefixLabel hc (P x) (Z x)) :
    ∃ x ∈ H, P x < s := by
  by_contra! hn
  obtain ⟨x,hx,-,-⟩ := h.near (s-1) (s+1) (by linarith) (by linarith)
  have hz := (hn x hx).trans_lt (h.order x hx)
  have hlt (e : ℂ) (he : e ≠ 0) : height e (γ s) < height e (γ (Z x)) := by
    have hd (y : ℝ) (hy : y ∈ Ioc s (Z x)) :
        ∃ u ∈ Icc s y, height e (γ u) < height e (γ y) := by
      obtain ⟨v,hv,-,hvy⟩ := h.near (s-1) y (by linarith) hy.1
      obtain ⟨w,hw,rfl⟩ := h.connected.intermediate_value hv hx h.last
        (show y ∈ Icc (Z v) (Z x) from ⟨hvy.le, hy.2⟩)
      obtain ⟨u,hu,hu'⟩ := (hl w hw).drop he
      exact ⟨u,⟨(hn w hw).trans hu.1,hu.2⟩,hu'⟩
    obtain ⟨u,hu,hu'⟩ := prefix_minimum ((height_continuous e).comp hc) le_rfl hz hd
    simpa only [Function.comp_apply,le_antisymm hu.2 hu.1] using hu'
  have h₁ := hlt 1 one_ne_zero
  have h₂ := hlt (-1) (by simp)
  simp only [height,one_mul,neg_mul,Complex.neg_im,neg_lt_neg_iff] at h₁ h₂
  exact (not_lt.mpr h₁.le) h₂

/-- A single configuration realizes every support bound. -/
theorem height_recut (h : End H P Z s) {hc : Continuous γ}
    (hl : ∀ x ∈ H, PrefixLabel hc (P x) (Z x)) :
    ∃ a < s, ∀ t ∈ Ioo a s, ∃ x ∈ H, P x = t ∧
      ∀ y ∈ Icc t (Z x), ∀ e : ℂ, e ≠ 0 →
        ∃ v ∈ Icc t s, height e (γ v) ≤ height e (γ y) := by
  obtain ⟨x₀,hx₀,hx⟩ := enters_incoming h hl
  refine ⟨P x₀,hx,?_⟩
  intro t ht
  obtain ⟨x,hxh,hxt,hsweep⟩ := h.cut hx₀ ht.1 ht.2
  refine ⟨x,hxh,hxt,?_⟩
  intro y hy e he
  rcases le_or_gt y s with hys | hys
  · exact ⟨y,⟨hy.1,hys⟩,le_rfl⟩
  have hd (u : ℝ) (hu : u ∈ Ioc s y) :
      ∃ v ∈ Icc t u, height e (γ v) < height e (γ u) := by
    obtain ⟨w,hw,htw,rfl⟩ := hsweep u ⟨hu.1,hu.2.trans hy.2⟩
    obtain ⟨v,hv,hv'⟩ := (hl w hw).drop he
    exact ⟨v,⟨htw.trans hv.1,hv.2⟩,hv'⟩
  obtain ⟨v,hv,hv'⟩ := prefix_minimum ((height_continuous e).comp hc) ht.2.le hys hd
  exact ⟨v,hv,hv'.le⟩

open MedialContact

private theorem dot_symm (u v : ℂ) : dot u v = dot v u := by
  rw [dot_coords, dot_coords]
  ring

private theorem height_dot (u v w : ℂ) :
    dot u (v-w) = height (Complex.I * conj u) v - height (Complex.I * conj u) w := by
  simp [dot, height, mul_assoc, mul_sub, Complex.mul_im]

private theorem direction_ne {u : ℂ} (hu : u ≠ 0) : Complex.I * conj u ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (by simpa)

/-- The two displacements to the acute vertices at an actual rectangle
or an open diagonal marker have nonpositive scalar product at P.
The two perpendicular legs need not have equal lengths. -/
theorem marker_nonacute {u v : ℂ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : dot u v = 0) :
    dot (u - r • (u+v)) (v - r • (u+v)) ≤ 0 := by
  have h : dot (u - r • (u+v)) (v - r • (u+v)) =
      -(r * (1 - r) * ((u+v).re^2 + (u+v).im^2)) + dot u v := by
    simp only [dot_coords, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [h, hp, add_zero]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2))
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Every sufficiently late incoming tail has a strictly obtuse pair
of actual chords from its first point. In particular it cannot fit
in any closed right-angle wedge based at that point. -/
theorem obtuse_tail (h : End H P Z s) {hc : Continuous γ}
    (hl : ∀ x ∈ H, PrefixLabel hc (P x) (Z x))
    (ha : ∀ x ∈ H, ∃ y ∈ Icc (P x) (Z x), γ y ≠ γ (P x) ∧
      dot (γ y - γ (P x)) (γ (Z x) - γ (P x)) ≤ 0) :
    ∃ a < s, ∀ t ∈ Ioo a s, ∃ u ∈ Ioc t s, ∃ v ∈ Ioc t s,
      dot (γ u - γ t) (γ v - γ t) < 0 := by
  obtain ⟨a,has,hr⟩ := height_recut h hl
  refine ⟨a,has,?_⟩
  intro t ht
  obtain ⟨x,hx,hxt,hs⟩ := hr t ht
  obtain ⟨y,hy,hy',hyz⟩ := ha x hx
  have hx' := hl x hx
  rw [hxt] at hy hy' hyz hx'
  have he := direction_ne (sub_ne_zero.mpr hy')
  obtain ⟨w,hw,hw'⟩ := hx'.drop he
  obtain ⟨v,hv,hv'⟩ := hs w hw _ he
  have hvy : dot (γ y - γ t) (γ v - γ t) < 0 := by
    rw [height_dot] at hyz ⊢
    exact lt_of_lt_of_le (sub_lt_sub_right (hv'.trans_lt hw') _) hyz
  rw [dot_symm] at hvy
  have hvt : γ v - γ t ≠ 0 := by
    intro hh
    simp [hh,dot] at hvy
  obtain ⟨u,hu,hu'⟩ := hs y hy _ (direction_ne hvt)
  have hvu : dot (γ v - γ t) (γ u - γ t) < 0 := by
    rw [height_dot] at hvy ⊢
    exact (sub_le_sub hu' le_rfl).trans_lt hvy
  have hvt' : t < v := lt_of_le_of_ne hv.1 (by
    rintro rfl
    exact hvt (sub_self _))
  have hut' : t < u := lt_of_le_of_ne hu.1 (by
    rintro rfl
    simp [dot] at hvu)
  exact ⟨v,⟨hvt',hv.2⟩,u,⟨hut',hu.2⟩,hvu⟩

end SquarePeg.TerminalAperture
