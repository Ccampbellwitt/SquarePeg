import SquarePeg.ProtectedTransfers

/-! At a supporting right angle neither base mark can have its adjacent
predicted corner strictly inside. This holds independently of square exclusion. -/

noncomputable section
namespace SquarePeg.Quadrant
open Set Support Slanted Exchange AlignedIncidence SideIndex

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {a : Circle} {p : Pair}

/-- In some rotated coordinates the whole closed region lies in the first
quadrant translated to the curve point at parameter `a`. -/
def RightAngleSupport (γ : Circle → ℂ) (ρ : ℂ → ℝ) (a : Circle) : Prop :=
  ∃ n : Circle, ∀ z : ℂ, 0 ≤ ρ z →
    depth n (γ a) ≤ depth n z ∧ Y n (γ a) ≤ Y n z

private theorem lowerY (d : Defining γ ρ) (n : Circle) {z : ℂ} (hz : 0 < ρ z) :
    ∃ w, 0 ≤ ρ w ∧ Y n w < Y n z := by
  obtain ⟨w,hw,h⟩ := lower_point d 0 (antipode n) hz
  have e (v : ℂ) : back 0 (antipode n) v = Y n v := by
    change -(0 * _ + (v / -(n : ℂ)).im) = _
    rw [zero_mul,zero_add,div_neg,Complex.neg_im,neg_neg]
    rfl
  exact ⟨w, hw, by rwa [e,e] at h⟩

/-- A quadrant test on the curve alone suffices. Neither coordinate
can have its minimum strictly inside the compact nonnegative region. -/
theorem RightAngleSupport.of_curve (d : Defining γ ρ) {n : Circle}
    (h : ∀ b : Circle, depth n (γ a) ≤ depth n (γ b) ∧ Y n (γ a) ≤ Y n (γ b)) :
    RightAngleSupport γ ρ a := by
  refine ⟨n,fun z hz => ?_⟩
  have cx : Continuous (depth n) := depth_cont.comp (continuous_const.prodMk continuous_id)
  have cy : Continuous (Y n) := by unfold Y; fun_prop (disch := exact n.coe_ne_zero)
  obtain ⟨u,hu,lu⟩ := d.region.exists_isMinOn ⟨z,hz⟩ cx.continuousOn
  obtain ⟨v,hv,lv⟩ := d.region.exists_isMinOn ⟨z,hz⟩ cy.continuousOn
  have eu : ρ u = 0 := by
    apply le_antisymm _ hu
    by_contra! pos
    obtain ⟨w,_,hw,_,lt,_⟩ := perturb d n pos
    exact not_le.mpr lt (lu hw)
  have ev : ρ v = 0 := by
    apply le_antisymm _ hv
    by_contra! pos
    obtain ⟨w,hw,lt⟩ := lowerY d n pos
    exact not_le.mpr lt (lv hw)
  obtain ⟨b,rfl⟩ := (d.zero _).mp eu
  obtain ⟨c,rfl⟩ := (d.zero _).mp ev
  exact ⟨(h b).1.trans (lu hz),(h c).2.trans (lv hz)⟩

/-- Any strict interior point has both rotated coordinates strictly above
their values at the support point. -/
theorem strict_quadrant (d : Defining γ ρ) {n : Circle}
    (h : ∀ z : ℂ, 0 ≤ ρ z → depth n (γ a) ≤ depth n z ∧ Y n (γ a) ≤ Y n z)
    {z : ℂ} (hz : 0 < ρ z) :
    depth n (γ a) < depth n z ∧ Y n (γ a) < Y n z := by
  obtain ⟨u,_,hu,_,lu,_⟩ := perturb d n hz
  obtain ⟨v,hv,lv⟩ := lowerY d n hz
  exact ⟨(h u hu).1.trans_lt lu,(h v hv).2.trans_lt lv⟩

/-- For the first base mark, the counterclockwise turn cannot have
strictly positive first coordinate relative to that mark. -/
theorem RightAngleSupport.first_nonpos (h : RightAngleSupport γ ρ a)
    (d : Defining γ ρ) (b : Circle) : ρ (first (γ a) (γ b)) ≤ 0 := by
  obtain ⟨n,hn⟩ := h
  have hb := (hn (γ b) ((d.zero _).mpr ⟨b,rfl⟩).ge).2
  apply le_of_not_gt
  intro pos
  have bad := (strict_quadrant d hn pos).1
  rw [(coords n (γ a) (γ b)).1] at bad
  linarith

/-- At the second base mark the clockwise turn instead fails in the
second coordinate. -/
theorem RightAngleSupport.second_nonpos (h : RightAngleSupport γ ρ a)
    (d : Defining γ ρ) (b : Circle) : ρ (second (γ b) (γ a)) ≤ 0 := by
  obtain ⟨n,hn⟩ := h
  have hb := (hn (γ b) ((d.zero _).mpr ⟨b,rfl⟩).ge).1
  apply le_of_not_gt
  intro pos
  have bad := (strict_quadrant d hn pos).2
  rw [(coords n (γ b) (γ a)).2.2.2] at bad
  linarith

/-- The bearing convention at zero lies outside the open first quadrant. -/
theorem inside_readings (hp : p ∈ inside γ ρ) :
    0 < ρ (first (γ p.1) (γ p.2)) ∧ 0 < ρ (second (γ p.1) (γ p.2)) := by
  let z := probe ρ (γ p.1) (γ p.2)
  have hs : bearing z ∈ sector := hp.2
  have nz : z ≠ 0 := by
    intro e
    rw [e] at hs
    simp [bearing,sector] at hs
  have pos := norm_pos_iff.mpr nz
  obtain ⟨hr,hi⟩ := probe_coords ρ (γ p.1) (γ p.2)
  rw [← hr,← hi]
  change 0 < z.re ∧ 0 < z.im
  have h := radial z
  rw [← h]
  simpa [Complex.mul_re,Complex.mul_im] using
    And.intro (mul_pos pos hs.1) (mul_pos pos hs.2)

/-- No pair with both predicted corners strictly inside can use the apex
of a supporting right angle as either of its two base marks. -/
theorem RightAngleSupport.exclude (h : RightAngleSupport γ ρ a)
    (d : Defining γ ρ) (hp : p ∈ inside γ ρ) : p.1 ≠ a ∧ p.2 ≠ a := by
  obtain ⟨l,r⟩ := inside_readings hp
  constructor
  · intro e
    rw [e] at l
    exact not_le.mpr l (h.first_nonpos d p.2)
  · intro e
    rw [e] at r
    exact not_le.mpr r (h.second_nonpos d p.1)

end SquarePeg.Quadrant
