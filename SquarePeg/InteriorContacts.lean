import SquarePeg.JordanChart

/-! # Interior and exterior disk contacts in every open parameter interval

Move a short distance into either side of the chart and take a
nearest boundary point. A compact part of a single period separates
the contact from all parameters outside the selected interval.
-/

namespace SquarePeg.InteriorContacts
open Set ChartBundle PolygonChart RhoAlphaConstruction

variable {γ : ℝ → ℂ}

private theorem close_positive (D : ChartData γ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ P : ℂ, 0 < D.ρ P ∧ dist (γ x) P < r := by
  obtain ⟨O,hO,hw⟩ :=
    (AnchoredChart.chartData_iff_exists_winding_one D.cont D.periodic D.inj).mp ⟨D⟩
  have hd := windingDichotomy_of_chartData D
  have hs := (WindingSeparation.sides D.cont D.periodic D.inj hd hO hw).2.2.1
  obtain ⟨P,hP,hnear⟩ := Metric.mem_closure_iff.mp (hs (mem_range_self x)) r hr
  refine ⟨P,?_,hnear⟩
  change 0 < windingRho γ P at hP
  have hn : P ∉ range γ := fun h =>
    hP.ne' ((windingRho_eq_zero_iff D.cont D.periodic D.inj hd P).mpr h)
  have hwP := winding_eq_one_of_windingRho_pos D.cont D.periodic D.inj hd hP
  apply lt_of_not_ge
  intro h
  exact zero_ne_one ((chartData_winding_ext D (D.ρoutside P h) hn).symm.trans hwP)

private theorem representative (D : ChartData γ) (x s : ℝ) :
    ∃ u ∈ Icc (x-1/2) (x+1/2), γ u = γ s := by
  let j : ℤ := ⌊s-(x-1/2)⌋
  have hj : (j : ℝ) ≤ s-(x-1/2) := Int.floor_le _
  have hj' : s-(x-1/2) < (j : ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨s-j,⟨by linarith,by linarith⟩,?_⟩
  simpa using (D.periodic.sub_zsmul_eq (x := s) j)

private theorem positive_disk {f : ℂ → ℝ} (cf : Continuous f)
    (boundary : ∀ Z, f Z = 0 ↔ Z ∈ range γ) {P : ℂ} (hP : 0 < f P)
    {r : ℝ} (hr : 0 < r) (lower : ∀ s, r ≤ dist (γ s) P)
    {Z : ℂ} (hz : dist Z P < r) : 0 < f Z := by
  apply lt_of_not_ge
  intro h
  have hc : IsConnected (Metric.ball P r) := Metric.isConnected_ball hr
  obtain ⟨W,hw,e⟩ := hc.isPreconnected.intermediate_value
    (Metric.mem_ball.mpr hz) (Metric.mem_ball_self hr) cf.continuousOn
    (show (0:ℝ) ∈ Icc (f Z) (f P) from ⟨h,hP.le⟩)
  obtain ⟨s,rfl⟩ := (boundary W).mp e
  exact (not_lt.mpr (lower s)) (Metric.mem_ball.mp hw)

private theorem dense_side (D : ChartData γ) (f : ℂ → ℝ) (cf : Continuous f)
    (boundary : ∀ Z, f Z = 0 ↔ Z ∈ range γ)
    (nearby : ∀ x : ℝ, ∀ r : ℝ, 0 < r → ∃ P : ℂ, 0 < f P ∧ dist (γ x) P < r)
    {a b : ℝ} (h : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ P : ℂ, 0 < ‖P - γ t‖ ∧
      ∀ Z : ℂ, ‖Z-P‖ < ‖P-γ t‖ → 0 < f Z := by
  obtain ⟨x,hax,hxb⟩ := exists_between h
  let J := Icc (x-1/2) (x+1/2)
  have cj : IsCompact J := isCompact_Icc
  have xj : x ∈ J := ⟨by linarith,by linarith⟩
  have hc := (cj.diff (isOpen_Ioo (a := a) (b := b))).image D.cont
  have hx : γ x ∈ (γ '' (J \ Ioo a b))ᶜ := by
    rintro ⟨y,⟨hy,ho⟩,e⟩
    rcases lt_trichotomy y x with lt|eq|gt
    · exact D.inj y x lt (by linarith [hy.1]) e
    · exact ho (eq.symm ▸ (show x ∈ Ioo a b from ⟨hax,hxb⟩))
    · exact D.inj x y gt (by linarith [hy.2]) e.symm
  obtain ⟨r,hr,sep⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl (γ x) hx
  obtain ⟨P,hP,hnear⟩ := nearby x _ (half_pos hr)
  obtain ⟨t,ht,hmin⟩ := cj.exists_isMinOn ⟨x,xj⟩
    (D.cont.dist continuous_const).continuousOn (f := fun u => dist (γ u) P)
  have lower (s : ℝ) : dist (γ t) P ≤ dist (γ s) P := by
    obtain ⟨u,hu,e⟩ := representative D x s
    rw [← e]
    exact hmin hu
  have ht' : t ∈ Ioo a b := by
    by_contra bad
    have near : dist (γ t) (γ x) < r := by
      have u := dist_triangle (γ t) P (γ x)
      rw [dist_comm P (γ x)] at u
      linarith only [u,hnear,lower x]
    exact sep (Metric.mem_ball.mpr near) ⟨t,⟨ht,bad⟩,rfl⟩
  have hn : γ t ≠ P := fun e => hP.ne' ((boundary P).mpr ⟨t,e⟩)
  refine ⟨t,ht',P,?_⟩
  rw [← dist_eq_norm,dist_comm P (γ t)]
  have hp := dist_pos.mpr hn
  exact ⟨hp,fun Z hz => positive_disk cf boundary hP hp lower (by rwa [dist_eq_norm])⟩

/-- Every open parameter interval contains a point of tangency to a
positive-radius open disk contained entirely in the chart interior. -/
theorem dense (D : ChartData γ) {a b : ℝ} (h : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ P : ℂ, 0 < ‖P - γ t‖ ∧
      ∀ Z : ℂ, ‖Z-P‖ < ‖P-γ t‖ → 0 < D.ρ Z := by
  exact dense_side D D.ρ D.ρcont D.ρboundary (fun x _ hr => close_positive D x hr) h

/-- Every open parameter interval also has an exterior disk contact. -/
theorem dense_exterior (D : ChartData γ) {a b : ℝ} (h : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ P : ℂ, 0 < ‖P - γ t‖ ∧
      ∀ Z : ℂ, ‖Z-P‖ < ‖P-γ t‖ → D.ρ Z < 0 := by
  have nearby (x : ℝ) (r : ℝ) (hr : 0 < r) :
      ∃ P : ℂ, 0 < -D.ρ P ∧ dist (γ x) P < r := by
    obtain ⟨O,hO,hw⟩ :=
      (AnchoredChart.chartData_iff_exists_winding_one D.cont D.periodic D.inj).mp ⟨D⟩
    have hd := windingDichotomy_of_chartData D
    have hs := (WindingSeparation.sides D.cont D.periodic D.inj hd hO hw).2.2.2
    obtain ⟨P,hP,hnear⟩ := Metric.mem_closure_iff.mp (hs (mem_range_self x)) r hr
    refine ⟨P,neg_pos.mpr ?_,hnear⟩
    change windingRho γ P < 0 at hP
    have hwP := winding_eq_zero_of_windingRho_neg D.cont D.periodic D.inj hd hP
    apply lt_of_not_ge
    intro hnonneg
    rcases hnonneg.eq_or_lt with he|hp
    · exact hP.ne ((windingRho_eq_zero_iff D.cont D.periodic D.inj hd P).mpr
        ((D.ρboundary P).mp he.symm))
    · exact zero_ne_one (hwP.symm.trans (chartData_winding_interior D hp))
  simpa only [neg_pos] using dense_side D (fun Z => -D.ρ Z) D.ρcont.neg
    (fun Z => by simp only [neg_eq_zero, D.ρboundary]) nearby h

end SquarePeg.InteriorContacts
