import SquarePeg.AnchorGeometry
import SquarePeg.WindingClassification
import SquarePeg.WindingSeparation
import SquarePeg.PinchLoopLinking

/-!
# Both lifted angles from a single point of winding one

First rule out any other nonzero winding by pasting two calibrated
phases of the same degree. On the exterior we use two first hits from
the interior point. On the interior we use two real-coordinate supports.
Transport needs no regularity of the curve beyond the embedding hypotheses.
-/

noncomputable section
namespace SquarePeg.AnchoredChart
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart
  RhoAlphaConstruction AnchorGeometry AnchorTransport LiftRedundancy

variable {γ : ℝ → ℂ} (hc : Continuous γ) (hp : Function.Periodic γ 1)
  (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v) {O : ℂ}

private theorem neg_bearing {v : ℂ} (hv : v ≠ 0) :
    bearing (-v) = Circle.exp π * bearing v := by
  rw [show -v = (-1 : ℂ) * v by ring, bearing_mul (by simp) hv]
  congr 1
  unfold bearing
  rw [Complex.arg_neg_one]

private theorem right_slit {z : ℂ} (hr : 0 ≤ z.re) (hne : z ≠ 0) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hr.eq_or_lt with h | h
  · right
    intro hi
    exact hne (Complex.ext h.symm hi)
  exact Or.inl h

private theorem exterior_anchor (a : ℝ) {g : ℂ → ℝ} (cg : Continuous g)
    (hO : 0 < windingRho γ O)
    (cut : ∀ W, windingRho γ W ≤ 0 → W ≠ γ a → (γ a - W) / (O - W) ∈ Complex.slitPlane) :
    Anchor γ {W | windingRho γ W ≤ 0}
      (fun W t => bearing (γ t - W) / (bearing (W - O) * Circle.exp (2 * π * g W))) a := by
  have ne (W) (h : windingRho γ W ≤ 0) : O ≠ W := by
    rintro rfl
    exact (not_le.mpr hO) h
  refine ⟨fun W => (Complex.arg ((γ a - W) / (O - W)) - π) / (2 * π) - g W, ?_, ?_⟩
  · intro W h
    have H : ContinuousAt (fun X : ℂ => (γ a - X) / (O - X)) W :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (ne W h.1))
    exact (((((Complex.continuousAt_arg (cut W h.1 h.2)).comp
      (f := fun X : ℂ => (γ a - X) / (O - X)) H).sub
      continuousAt_const).div_const _).sub cg.continuousAt).continuousWithinAt
  · intro W h hwa
    have n := ne W h
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0),
      Circle.exp_sub, Circle.exp_sub]
    change bearing ((γ a - W) / (O - W)) / Circle.exp π / Circle.exp (2 * π * g W) =
      bearing (γ a - W) / (bearing (W - O) * Circle.exp (2 * π * g W))
    rw [PinchLoopLinking.bearing_div' (sub_ne_zero.mpr hwa.symm) (sub_ne_zero.mpr n),
      show W - O = -(O - W) by ring, neg_bearing (sub_ne_zero.mpr n)]
    -- The two ways of writing the half turn differ by a full turn.
    rw [div_div, div_div]
    congr 1
    ac_rfl

private def innerMap (γ : ℝ → ℂ) (Z : ℂ) (t : ℝ) : Circle :=
  bearing (Z - γ t) / Circle.exp (2 * π * t)

private theorem left_anchor (a : ℝ)
    (h : ∀ W, 0 ≤ windingRho γ W → (γ a).re ≤ W.re) :
    Anchor γ {W | 0 ≤ windingRho γ W} (innerMap γ) a := by
  refine ⟨fun W => Complex.arg (W - γ a) / (2 * π) - a, ?_, ?_⟩
  · intro W hw
    have hm := right_slit (show 0 ≤ (W - γ a).re from sub_nonneg.mpr (h W hw.1))
      (sub_ne_zero.mpr hw.2)
    exact ((((Complex.continuousAt_arg hm).comp (f := fun X => X - γ a)
      (continuousAt_id.sub continuousAt_const)).div_const _).sub continuousAt_const).continuousWithinAt
  · intro W _ _
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Circle.exp_sub]
    rfl

private theorem right_anchor (a : ℝ)
    (h : ∀ W, 0 ≤ windingRho γ W → W.re ≤ (γ a).re) :
    Anchor γ {W | 0 ≤ windingRho γ W} (innerMap γ) a := by
  refine ⟨fun W => (π + Complex.arg (γ a - W)) / (2 * π) - a, ?_, ?_⟩
  · intro W hw
    have hm := right_slit (show 0 ≤ (γ a - W).re from sub_nonneg.mpr (h W hw.1))
      (sub_ne_zero.mpr hw.2.symm)
    exact (((continuousAt_const.add ((Complex.continuousAt_arg hm).comp
      (continuousAt_const.sub continuousAt_id))).div_const _).sub continuousAt_const).continuousWithinAt
  · intro W _ hne
    unfold innerMap
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Circle.exp_sub,
      Circle.exp_add, show W - γ a = -(γ a - W) by ring, neg_bearing (sub_ne_zero.mpr hne.symm)]
    rfl

include hc hp hi in
/-- Existence of the two lifts on both deleted products, including at
boundary pairs. The resulting α is the bearing corrected at O. -/
theorem twoLifts_of_winding_one (hO : O ∉ range γ) (hw : winding γ O = 1) :
    Nonempty (TwoLifts γ) := by
  have hd := WindingClassification.dichotomy hc hp hi hO hw
  obtain ⟨hI, hE, dI, dE⟩ := WindingSeparation.sides hc hp hi hd hO hw
  have hpos := windingRho_pos_of_winding_eq_one hc hp hi hd hO hw
  obtain ⟨g, cg, hg⟩ := bearingCorrection hc hp hi hO hw
  let α := fun W => bearing (W - O) * Circle.exp (2 * π * g W)
  let outer := {W | windingRho γ W ≤ 0}
  let inner := {W | 0 ≤ windingRho γ W}
  have zero := LiftRedundancy.windingRho_eq_zero_iff hc hp hi
  have cα : ContinuousOn α outer := by
    rw [continuousOn_iff_continuous_restrict]
    apply Continuous.mul
    · apply continuous_bearing (continuous_subtype_val.sub continuous_const)
      rintro ⟨W,hW⟩
      apply sub_ne_zero.mpr
      intro e
      change W = O at e
      exact (not_le.mpr hpos) (e ▸ (show windingRho γ W ≤ 0 from hW))
    · exact Circle.exp.continuous.comp (continuous_const.mul (cg.comp continuous_subtype_val))
  have de : outer ⊆ closure {z | windingRho γ z < 0} := by
    intro W hW
    rcases lt_or_eq_of_le (show windingRho γ W ≤ 0 from hW) with h | h
    · exact subset_closure h
    · exact dE ((zero W).mp h)
  have di : inner ⊆ closure {z | 0 < windingRho γ z} := by
    intro W hW
    rcases lt_or_eq_of_le (show 0 ≤ windingRho γ W from hW) with h | h
    · exact subset_closure h
    · exact dI ((zero W).mp h.symm)
  obtain ⟨a,b,hab,ha,hb⟩ := exists_exterior_anchors hc hp hi hpos
  obtain ⟨χ,cχ,eχ⟩ := two_anchor hc hp hi hE de
    (fun {W} h => show windingRho γ W ≤ 0 from le_of_lt h)
    (fun W h m => (ne_of_lt h) ((zero W).mpr m))
    (m := 0) (fun W h => by simpa using winding_eq_zero_of_windingRho_neg hc hp hi hd h)
    hab (F := fun W t => bearing (γ t - W) / α W)
    (fun W _ t s _ _ => by simp [div_div_div_cancel_right])
    (exterior_anchor a cg hpos ha) (exterior_anchor b cg hpos hb)
  obtain ⟨l,r,hlr,hbounds⟩ := exists_interior_anchors hc hp hi hpos
  have ratio : ∀ W ∈ inner, ∀ t s, W ≠ γ t → W ≠ γ s →
      innerMap γ W t / innerMap γ W s =
        (bearing (γ t - W) / bearing (γ s - W)) /
        Circle.exp (2 * π * ((↑(1 : ℤ) : ℝ) * (t - s))) := by
    intro W _ t s h₁ h₂
    unfold innerMap
    rw [div_div_div_comm, Int.cast_one, one_mul, mul_sub, Circle.exp_sub,
      show W - γ t = -(γ t - W) by ring, show W - γ s = -(γ s - W) by ring,
      neg_bearing (sub_ne_zero.mpr h₁.symm), neg_bearing (sub_ne_zero.mpr h₂.symm),
      mul_div_mul_left_eq_div]
  obtain ⟨ψ,cψ,eψ⟩ := two_anchor hc hp hi hI di
    (fun {W} h => show 0 ≤ windingRho γ W from le_of_lt h)
    (fun W h m => (ne_of_gt h) ((zero W).mpr m))
    (m := 1) (fun W h => by simpa using winding_eq_one_of_windingRho_pos hc hp hi hd h)
    hlr ratio (left_anchor l (fun W h => (hbounds W h).1))
      (right_anchor r (fun W h => (hbounds W h).2))
  refine ⟨⟨α, cα, hg, χ, cχ, eχ, fun X Z => ψ Z X, ?_, ?_⟩⟩
  · exact cψ.comp continuous_swap.continuousOn (fun _ h => ⟨h.2.1,h.1,h.2.2.symm⟩)
  · rintro _ ⟨t,rfl⟩ Z hZ ht
    rw [show α (γ t) = _ from hg t]
    exact eψ Z hZ t ht.symm

include hc hp hi in
theorem chartData_iff_exists_winding_one :
    Nonempty (ChartData γ) ↔ ∃ O ∉ range γ, winding γ O = 1 := by
  constructor
  · intro h
    obtain ⟨L⟩ := (chartData_iff_twoLifts hc hp hi).mp h
    exact (alphaExtension_iff_exists_winding_one hc hp hi).mp ⟨L.α,L.αcont,L.param⟩
  · rintro ⟨O,hO,hw⟩
    exact (chartData_iff_twoLifts hc hp hi).mpr (twoLifts_of_winding_one hc hp hi hO hw)

end SquarePeg.AnchoredChart
end
