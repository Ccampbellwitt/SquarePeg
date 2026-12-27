import SquarePeg.AnchoredChart

/-!
# Orientation, chord degree and chart existence for Jordan curves

After possibly reversing the parametrization every embedded circle
admits a calibrated chart on its original image. In either orientation
the nonzero winding equals the chord degree.
-/

noncomputable section
namespace SquarePeg.JordanChart
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart
  RhoAlphaConstruction LiftRedundancy SignIdentification ChordDegree
  WindingClassification AnchoredChart
open scoped unitInterval

variable {γ : ℝ → ℂ} (hc : Continuous γ) (hp : Function.Periodic γ 1)
  (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v) {O : ℂ}

def reverse (γ : ℝ → ℂ) (t : ℝ) : ℂ := γ (1-t)

theorem range_reverse (γ : ℝ → ℂ) : range (reverse γ) = range γ := by
  ext W
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨1-s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨1-s,by simp [reverse]⟩

private theorem change_symm {f : I → ℂ} (h : Clear f) :
    change (fun s => f (unitInterval.symm s)) = -change f := by
  obtain ⟨l,hl⟩ := h.lift
  have hr : Reads (fun s => f (unitInterval.symm s)) (fun s => l (unitInterval.symm s)) :=
    ⟨hl.1.comp unitInterval.continuous_symm,fun s => hl.2 _⟩
  rw [hr.eval,hl.eval,unitInterval.symm_one,unitInterval.symm_zero,neg_sub]

include hc in
theorem winding_reverse (hO : O ∉ range γ) :
    winding (reverse γ) O = -winding γ O := by
  have clear : Clear (fun s : I => γ s - O) :=
    ⟨(hc.comp continuous_subtype_val).sub continuous_const,
      fun s => sub_ne_zero.mpr (fun h => hO ⟨s,h⟩)⟩
  unfold winding
  rw [← neg_div,← change_symm clear]
  rfl

include hc hp hi in
theorem chordDeg_reverse :
    chordDeg (reverse γ) (1/2) = -chordDeg γ (1/2) := by
  have clear : Clear (fun s : I => γ (s + 1/2 : ℝ) - γ s) := by
    refine ⟨(hc.comp (continuous_subtype_val.add continuous_const)).sub
      (hc.comp continuous_subtype_val),fun s => sub_ne_zero.mpr ?_⟩
    exact (hi s (s + 1/2 : ℝ) (by linarith) (by linarith)).symm
  have e : (fun s : I => reverse γ (s + 1/2 : ℝ) - reverse γ s) =
      (fun s : I => γ ((unitInterval.symm s : ℝ) + 1/2) - γ (unitInterval.symm s)) := by
    funext s
    rw [reverse,reverse,unitInterval.coe_symm_eq,
      show 1 - (s : ℝ) + 1/2 = 1 - ((s : ℝ) + 1/2) + 1 by ring,hp]
  unfold chordDeg
  rw [e,change_symm clear,neg_div]

include hc hp hi in
theorem reverse_chart (hO : O ∉ range γ) (hw : winding γ O = -1) :
    Nonempty (ChartData (reverse γ)) := by
  have cr : Continuous (reverse γ) := hc.comp (continuous_const.sub continuous_id)
  have pr : Function.Periodic (reverse γ) 1 := by
    intro t
    rw [reverse,reverse,show 1 - t = 1 - (t + 1) + 1 by ring,hp]
  have ir : ∀ u v : ℝ, u < v → v < u + 1 → reverse γ u ≠ reverse γ v :=
    fun u v huv hvu => (hi (1-v) (1-u) (by linarith) (by linarith)).symm
  exact (chartData_iff_exists_winding_one cr pr ir).mpr
    ⟨O,by rwa [range_reverse],by rw [winding_reverse hc hO,hw,neg_neg]⟩

include hc hp hi in
theorem winding_eq_chordDeg (hO : O ∉ range γ) (hw : winding γ O ≠ 0) :
    winding γ O = chordDeg γ (1/2) := by
  have hh : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  rcases winding_sign hc hp hi hO hw with h|h
  · obtain ⟨L⟩ := twoLifts_of_winding_one hc hp hi hO h
    exact h.trans (chordDeg_eq_one_of_twoLifts hc hp hi L hh).symm
  · obtain ⟨D⟩ := reverse_chart hc hp hi hO h
    obtain ⟨L⟩ := (chartData_iff_twoLifts D.cont D.periodic D.inj).mp ⟨D⟩
    have e := chordDeg_eq_one_of_twoLifts D.cont D.periodic D.inj L hh
    rw [chordDeg_reverse hc hp hi] at e
    linarith

include hc hp hi in
theorem local_winding_sign : LocalWindingSign γ := by
  intro _ _
  refine ⟨1,one_pos,fun W hW _ => ?_⟩
  exact or_iff_not_imp_left.mpr (winding_eq_chordDeg hc hp hi hW)

include hc hp hi in
theorem chart_iff_chordDegreeOne : Nonempty (ChartData γ) ↔ ChordDegreeOne γ := by
  constructor
  · intro h
    obtain ⟨L⟩ := (chartData_iff_twoLifts hc hp hi).mp h
    exact fun _ hδ => chordDeg_eq_one_of_twoLifts hc hp hi L hδ
  · intro h
    obtain ⟨O,hO,hw⟩ := AnchorTransport.exists_nonzero_winding hc hp hi
    exact (chartData_iff_exists_winding_one hc hp hi).mpr
      ⟨O,hO,(winding_eq_chordDeg hc hp hi hO hw).trans (h _ (by norm_num))⟩

include hc hp hi in
theorem oriented_chart : Nonempty (ChartData γ) ∨ Nonempty (ChartData (reverse γ)) := by
  obtain ⟨O,hO,hs,_⟩ := exists_orientation hc hp hi
  rcases hs with h | h
  · exact Or.inl ((chartData_iff_exists_winding_one hc hp hi).mpr ⟨O,hO,h⟩)
  · exact Or.inr (reverse_chart hc hp hi hO h)

/-- A circle embedding has an oriented chart on exactly the same set.
The construction leaves every point in the plane fixed. -/
theorem chart_on_range {Γ : Circle → ℂ} (hΓ : Continuous Γ) (hι : Function.Injective Γ) :
    ∃ g : ℝ → ℂ, range g = range Γ ∧ Nonempty (ChartData g) := by
  let g : ℝ → ℂ := fun t => Γ (Circle.exp (2 * π * t))
  obtain ⟨D⟩ := chartData_unitCircle
  have cg : Continuous g :=
    hΓ.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have pg : Function.Periodic g 1 := by
    intro t
    simp [g,mul_add,Circle.exp_add,Circle.exp_two_pi]
  have ig : ∀ u v : ℝ, u < v → v < u + 1 → g u ≠ g v := by
    intro u v h h' e
    exact D.inj u v h h' (congrArg (fun z : Circle => (z : ℂ)) (hι e))
  have rg : range g = range Γ := by
    ext W
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨z,rfl⟩
      refine ⟨Complex.arg (z : ℂ) / (2 * π),?_⟩
      dsimp only [g]
      rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0),Circle.exp_arg]
  rcases oriented_chart cg pg ig with h|h
  · exact ⟨g,rg,h⟩
  · exact ⟨reverse g,(range_reverse g).trans rg,h⟩

theorem sectors_on_range {Γ : Circle → ℂ} (hΓ : Continuous Γ) (hι : Function.Injective Γ) :
    ∃ g : ℝ → ℂ, range g = range Γ ∧ ∃ k : SidePasting.Sectors g, SidePasting.Calibrated k := by
  obtain ⟨g,rg,⟨D⟩⟩ := chart_on_range hΓ hι
  exact ⟨g,rg,D.sectors,D.calibrated⟩

include hc hp hi in
/-- A point lying beyond the largest radial coordinate is exterior. -/
theorem distant (hd : WindingDichotomy γ) {Z : ℂ} (hz : ∀ t, ‖γ t‖ < ‖Z‖) :
    windingRho γ Z < 0 := by
  let w : ℂ := ↑‖Z‖
  have hw : ‖w‖ = ‖Z‖ := by simp [w]
  have hr : ∀ t, (γ t).re < w.re := fun t => (Complex.re_le_norm _).trans_lt (hz t)
  have hm : w ∉ range γ := by
    rintro ⟨t,e⟩
    exact (hz t).ne ((congrArg norm e).trans hw)
  have he := windingRho_neg_of_winding_eq_zero hc hp hi hd hm
    (winding_eq_zero_of_re_gt hc hp hr)
  exact WindingSeparation.outer_sphere hc hp hi hd (p := 0) he
    (fun t => by rw [dist_zero_right,dist_zero_right,hw]; exact hz t)
    (show Z ∈ Metric.sphere (0:ℂ) (dist w 0) by simp [Metric.mem_sphere,hw])

/-- Jordan separation in terms of the image of the original embedding.
Both complementary domains have the entire curve as frontier. -/
theorem separation {Γ : Circle → ℂ} (hΓ : Continuous Γ) (hι : Function.Injective Γ) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = (range Γ)ᶜ ∧ frontier U = range Γ ∧
      frontier V = range Γ ∧ Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V := by
  obtain ⟨g,eg,⟨D⟩⟩ := chart_on_range hΓ hι
  obtain ⟨O,hO,hw⟩ := (chartData_iff_exists_winding_one D.cont D.periodic D.inj).mp ⟨D⟩
  have hd := WindingClassification.dichotomy D.cont D.periodic D.inj hO hw
  obtain ⟨ku,kv,du,dv⟩ := WindingSeparation.sides D.cont D.periodic D.inj hd hO hw
  have c := LiftRedundancy.continuous_windingRho D.cont D.periodic D.inj
  have zero := LiftRedundancy.windingRho_eq_zero_iff D.cont D.periodic D.inj
  let U := {Z | 0 < windingRho g Z}
  let V := {Z | windingRho g Z < 0}
  have ou : IsOpen U := isOpen_lt continuous_const c
  have ov : IsOpen V := isOpen_lt c continuous_const
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp
    (RhoAlphaConstruction.isCompact_range D.cont D.periodic D.inj).isBounded
  have far {Z : ℂ} (h : M < ‖Z‖) : Z ∈ V := by
    apply distant D.cont D.periodic D.inj hd
    intro t
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hM (mem_range_self t)) h
  rw [← eg]
  refine ⟨U,V,ou,ov,ku,kv,disjoint_left.mpr (fun z h he =>
    lt_asymm (show 0 < windingRho g z from h) he),
    ?_,?_,?_,?_,?_⟩
  · ext z
    change 0 < windingRho g z ∨ windingRho g z < 0 ↔ z ∉ range g
    rw [← zero z]
    exact ⟨fun h => h.elim (fun a => a.ne') (fun a => a.ne),
      fun h => (lt_or_gt_of_ne h).symm⟩
  · rw [ou.frontier_eq]
    have sub : closure U ⊆ {Z | 0 ≤ windingRho g Z} :=
      closure_minimal (fun {z} h => show 0 ≤ windingRho g z from le_of_lt h)
        (isClosed_le continuous_const c)
    exact Subset.antisymm (fun z h => (zero z).mp (le_antisymm (not_lt.mp h.2) (sub h.1)))
      (fun z hz => ⟨du hz,fun h => (show 0 < windingRho g z from h).ne ((zero z).mpr hz).symm⟩)
  · rw [ov.frontier_eq]
    have sub : closure V ⊆ {Z | windingRho g Z ≤ 0} :=
      closure_minimal (fun {z} h => show windingRho g z ≤ 0 from le_of_lt h)
        (isClosed_le c continuous_const)
    exact Subset.antisymm (fun z h => (zero z).mp (le_antisymm (sub h.1) (not_lt.mp h.2)))
      (fun z hz => ⟨dv hz,fun h => (show windingRho g z < 0 from h).ne ((zero z).mpr hz)⟩)
  · refine (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mpr ⟨M,fun Z hz => ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => lt_asymm (show 0 < windingRho g Z from hz) (far h))
  · intro hv
    obtain ⟨L,hL⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp hv
    let Z : ℂ := ↑(max M L + 1)
    have hr : max M L < ‖Z‖ := by
      rw [show Z = ((max M L + 1 : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
      linarith [le_abs_self (max M L + 1)]
    have hz := hL (far ((le_max_left M L).trans_lt hr))
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (not_le.mpr ((le_max_right M L).trans_lt hr)) hz

end SquarePeg.JordanChart
end
