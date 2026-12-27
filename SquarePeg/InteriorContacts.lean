import SquarePeg.JordanChart

/-! # Interior disk contacts in every open parameter interval

Move a short distance into the positive side of the chart and take a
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

private theorem positive_disk (D : ChartData γ) {P : ℂ} (hP : 0 < D.ρ P)
    {r : ℝ} (hr : 0 < r) (lower : ∀ s, r ≤ dist (γ s) P)
    {Z : ℂ} (hz : dist Z P < r) : 0 < D.ρ Z := by
  apply lt_of_not_ge
  intro h
  have hc : IsConnected (Metric.ball P r) := Metric.isConnected_ball hr
  obtain ⟨W,hw,e⟩ := hc.isPreconnected.intermediate_value
    (Metric.mem_ball.mpr hz) (Metric.mem_ball_self hr) D.ρcont.continuousOn
    (show (0:ℝ) ∈ Icc (D.ρ Z) (D.ρ P) from ⟨h,hP.le⟩)
  obtain ⟨s,rfl⟩ := (D.ρboundary W).mp e
  exact (not_lt.mpr (lower s)) (Metric.mem_ball.mp hw)

/-- Every open parameter interval contains a point of tangency to a
positive-radius open disk contained entirely in the chart interior. -/
theorem dense (D : ChartData γ) {a b : ℝ} (h : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ P : ℂ, 0 < ‖P - γ t‖ ∧
      ∀ Z : ℂ, ‖Z-P‖ < ‖P-γ t‖ → 0 < D.ρ Z := by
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
  obtain ⟨P,hP,hnear⟩ := close_positive D x (half_pos hr)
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
  have hn : γ t ≠ P := fun e => hP.ne' ((D.ρboundary P).mpr ⟨t,e⟩)
  refine ⟨t,ht',P,?_⟩
  rw [← dist_eq_norm,dist_comm P (γ t)]
  have hp := dist_pos.mpr hn
  exact ⟨hp,fun Z hz => positive_disk D hP hp lower (by rwa [dist_eq_norm])⟩

end SquarePeg.InteriorContacts
