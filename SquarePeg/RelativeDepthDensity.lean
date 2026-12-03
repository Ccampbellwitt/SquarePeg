import SquarePeg.FilteredBarcode

namespace SquarePeg

/-! Algebraic supports for relative persistence and square-density reduction.
No extended Floer complex or planar measure construction is assumed to exist
by this module. The scalar hypotheses below are supplied by separate arguments. -/

/-- A quotient correction removes a filling from the quotient without
changing its boundary. -/
theorem relative_depth_correct {D B : Type*} [AddCommGroup D] [AddCommGroup B]
    (d : D →+ D) (q : D →+ B) (x y z : D)
    (hdy : d y = x) (hdz : d (d z) = 0)
    (hqz : q (d z) = q y) :
    d (y - d z) = x ∧ q (y - d z) = 0 := by
  constructor
  · rw [map_sub, hdy, hdz, sub_zero]
  · rw [map_sub, hqz, sub_self]

/-- Subtract a lifted cycle before correcting a quotient boundary. -/
theorem relative_depth_lift_correct {D B : Type*} [AddCommGroup D] [AddCommGroup B]
    (d : D →+ D) (q : D →+ B) (x y c z : D)
    (hdy : d y = x) (hdc : d c = 0) (hdz : d (d z) = 0)
    (hqz : q (d z) = q y - q c) :
    d (y-c-d z) = x ∧ q (y-c-d z) = 0 := by
  constructor
  · rw [map_sub, map_sub, hdy, hdc, hdz, sub_zero, sub_zero]
  · rw [map_sub, map_sub, hqz, sub_self]

/-- The two elementary identities underlying the asymmetric interleaving. -/
theorem relative_contraction_cycle {D : Type*} [AddCommGroup D]
    (d h : D →+ D) (x : D)
    (hc : d (h x) + h (d x) = x) (hx : d x = 0) :
    d (h x) = x := by
  rwa [hx, map_zero, add_zero] at hc

theorem relative_contraction_quotient {D B : Type*}
    [AddCommGroup D] [AddCommGroup B]
    (d h : D →+ D) (q : D →+ B) (y : D)
    (hc : d (h y) + h (d y) = y) :
    q (h (d y)) = q y - q (d (h y)) := by
  have he : h (d y) = y - d (h y) := by
    apply eq_sub_of_add_eq
    rw [add_comm]
    exact hc
  rw [he, map_sub]

theorem relative_depth_budget (a betaD betaB lift y c z : ℝ)
    (hD : y ≤ a+betaD) (hl : c ≤ y+lift)
    (hB : z ≤ max y c+betaB)
    (hb : 0 ≤ betaB) (hp : 0 ≤ lift) :
    max (max y c) z ≤ a+betaD+betaB+lift := by
  have hm : max y c ≤ a+betaD+lift := by
    apply max_le <;> linarith
  apply max_le <;> linarith

theorem relative_depth_symmetric (betaK betaB eps : ℝ)
    (h₁ : betaK ≤ betaB+eps) (h₂ : betaB ≤ betaK+eps) :
    |betaK-betaB| ≤ eps := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem relative_local_rank (r lo hi : ℕ) (hl : lo ≤ r) (hh : r ≤ hi)
    (hlo : lo = 2) (hhi : hi = 2) : r = 2 := by omega

theorem relative_local_rank_conflict (r : ℕ) (hr : r = 2) (h₄ : r % 4 = 0) :
    False := by omega

/-- A feasible central-window width follows from strict budget slack. -/
theorem relative_local_window (E w eps : ℝ)
    (hw : 0 ≤ w) (he : 0 ≤ eps) (h : 2*w+4*eps < E) :
    ∃ h : ℝ, w+eps < h ∧ 2*h+2*eps < E := by
  refine ⟨(w+eps+(E-2*eps)/2)/2, ?_, ?_⟩ <;> linarith

theorem relative_period_double (A : ℝ) (k₁ k₂ : ℤ) (h : k₁ = k₂) :
    A*((k₁:ℝ)+(k₂:ℝ)) = 2*A*(k₁:ℝ) := by
  rw [h]
  ring

theorem relative_period_positive (A energy : ℝ) (k : ℕ)
    (hA : 0 < A) (hk : 0 < k) (hE : energy = 2*A*(k:ℝ)) :
    2*A ≤ energy := by
  have hn : 1 ≤ k := by omega
  have hr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ 2*A := by linarith
  have hm := mul_le_mul_of_nonneg_left hr hp
  linarith

/-- Distance to an action lattice is supplied by the geometric argument. -/
theorem relative_mixed_gap (A h w a period e energy : ℝ)
    (hcenter : |a-A/2| ≤ h) (herr : |e| ≤ w)
    (hperiod : A/2-h ≤ |a-period|)
    (henergy : energy = |a-period+e|) :
    A/2-h-w ≤ energy := by
  have ht : |a-period| ≤ |a-period+e| + |-e| := by
    have heq : a-period = (a-period+e)+(-e) := by ring
    conv_lhs => rw [heq]
    exact abs_add_le _ _
  rw [abs_neg, ← henergy] at ht
  linarith

theorem relative_spectral_lift (l b eps : ℝ)
    (hl : l ≤ b) (hh : b ≤ l+eps) : 0 ≤ b-l ∧ b-l ≤ eps := by
  exact ⟨by linarith, by linarith⟩

theorem relative_polarization (A l₁ l₂ b eps w : ℝ)
    (hl : l₁ ≤ A/2) (hreflect : l₁+l₂=A)
    (hbirth : l₁ ≤ b ∧ b ≤ l₁+eps)
    (hband : b ≤ w ∨ A-w ≤ b)
    (hbudget : eps+w < A/2) :
    l₁ ≤ w ∧ A-w ≤ l₂ := by
  rcases hband with h | h
  · exact ⟨by linarith [hbirth.1], by linarith [hbirth.1]⟩
  · exfalso
    linarith [hbirth.2]

/-- Four binary indicators with no complete orbit have sum at most three. -/
theorem density_orbit_three (i₀ i₁ i₂ i₃ : ℕ)
    (h₀ : i₀ ≤ 1) (h₁ : i₁ ≤ 1) (h₂ : i₂ ≤ 1) (h₃ : i₃ ≤ 1)
    (hmiss : ¬ (i₀=1 ∧ i₁=1 ∧ i₂=1 ∧ i₃=1)) :
    i₀+i₁+i₂+i₃ ≤ 3 := by omega

/-- Four sets of equal measure in a common region must intersect if
their complement union cannot cover the region. This is the scalar
consequence of the union bound. -/
theorem density_intersection_lower (total occupied intersection : ℝ)
    (h : total-intersection ≤ 4*(total-occupied)) :
    4*occupied-3*total ≤ intersection := by linarith

theorem density_three_quarters (total occupied intersection : ℝ)
    (h : total-intersection ≤ 4*(total-occupied))
    (hd : 3*total < 4*occupied) : 0 < intersection := by linarith

/-- With all complete rotation orbits inside the inner disk, the
outer annulus has occupancy at most three quarters. -/
theorem density_radius_area (total inner occupied : ℝ)
    (h : occupied ≤ inner+3*(total-inner)/4) :
    4*occupied-3*total ≤ inner := by linarith

theorem density_radius_sq (R rho f : ℝ)
    (h : f*R^2 ≤ rho^2+3*(R^2-rho^2)/4) :
    (4*f-3)*R^2 ≤ rho^2 := by nlinarith only [h]

theorem relative_displacement_budget (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ 30*r^2 := by positivity

theorem relative_detector_continuation (E energy drop sigma : ℝ)
    (he : E ≤ energy) (hd : energy ≤ drop+sigma) :
    E-sigma ≤ drop := by linarith

theorem directional_gap_transfer (A budget l₁ l₂ w : ℝ)
    (hdual : l₁+l₂=A) (hupper : l₂ ≤ budget) (hpolar : l₁ ≤ w) :
    A-budget ≤ w := by linarith

end SquarePeg
