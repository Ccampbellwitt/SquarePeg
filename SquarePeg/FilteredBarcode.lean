import SquarePeg.SpectralFourPoint

namespace SquarePeg

/-! Abstract chain algebra and scalar supports for filtered end
localization. The Floer and geometric hypotheses are not proved here. -/

/-- The chain-homotopy filling identity, independently of Floer theory. -/
theorem barcode_fill_transfer {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    (dC : C →+ C) (dD : D →+ D) (f : C →+ D) (g : D →+ C)
    (K : D →+ D)
    (hf : ∀ z, dD (f z) = f (dC z))
    (hh : ∀ z, dD (K z) + K (dD z) = z - f (g z))
    (x : D) (y : C) (hx : dD x = 0) (hy : dC y = g x) :
    dD (f y + K x) = x := by
  have h := hh x
  rw [hx, map_zero, add_zero] at h
  rw [map_add, hf, hy, h]
  abel

/-- Correcting two pieces of a cycle by a filling yields cycles
whose sum is the original cycle. Works over any additive group. -/
theorem barcode_split_cycles {C : Type*} [AddCommGroup C]
    (d : C →+ C) (xp xm y : C)
    (hx : d (xp + xm) = 0) (hy : d y = d xp) :
    d (xp-y) = 0 ∧ d (xm+y) = 0 ∧ (xp-y)+(xm+y)=xp+xm := by
  rw [map_add] at hx
  constructor
  · rw [map_sub, hy, sub_self]
  constructor
  · rw [map_add, hy, add_comm]
    exact hx
  · abel

/-- Filtration of a transferred filling is bounded by the maximum
of the chain-map and homotopy costs. -/
theorem barcode_transfer_budget (a q p beta h fy kx z : ℝ)
    (hf : fy ≤ a+q+beta+p) (hk : kx ≤ a+h)
    (hz : z ≤ max fy kx) :
    z ≤ a+max (beta+p+q) h := by
  apply le_trans hz
  apply max_le
  · linarith only [hf, le_max_left (beta+p+q) h]
  · linarith only [hk, le_max_right (beta+p+q) h]

theorem barcode_depth_stability (C D p q h : ℝ)
    (hC : 0 ≤ C) (hh : h ≤ p+q)
    (hD : D ≤ max (C+p+q) h) :
    D ≤ C+p+q := by
  exact le_trans hD (max_le (le_refl _) (by linarith))

theorem barcode_symmetric_depth_stability (C D p q : ℝ)
    (h1 : D ≤ C+p+q) (h2 : C ≤ D+p+q) :
    |D-C| ≤ p+q := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The first split filling falls below the essential level minus
the continuation error if the depth is smaller than e-sigma. -/
theorem barcode_split_budget (a e sigma beta y : ℝ)
    (hb : beta+sigma < e) (hy : y ≤ a-e+beta) :
    y < a-sigma := by linarith

/-- With a controlled exchange map, same-end terms and terms from
the lower-action other end cannot reach the essential level. -/
theorem barcode_exchange_low (a e sigma x y : ℝ)
    (he : sigma < e) (hx : x ≤ a-e+sigma) (hy : y < a-sigma) :
    max x (y+sigma) < a := by
  exact max_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Cross-end terms of the projected boundary filling are strictly
below the essential action. -/
theorem barcode_cross_fill_low (a e sigma beta b term : ℝ)
    (hb : beta+sigma < e) (hf : b ≤ a+sigma+beta)
    (ht : term ≤ b-e) : term < a := by linarith

theorem barcode_depth_obstruction (e sigma beta : ℝ)
    (h : ¬ beta+sigma < e) : e ≤ beta+sigma := le_of_not_gt h

theorem barcode_first_long_interval (a e sigma b d : ℝ)
    (hb : b ≤ a-e) (hd : a-sigma ≤ d) :
    e-sigma ≤ d-b := by linarith

theorem barcode_second_long_interval (a e sigma b d : ℝ)
    (hb : b ≤ a+sigma) (hd : a+e ≤ d) :
    e-sigma ≤ d-b := by linarith

/-- Mod-two recurrence for finite intervals from paired generators. -/
theorem barcode_parity_step (c h n prev : ℕ)
    (hc : c % 2 = 0) (hs : c = h+n+prev) :
    n % 2 = (h+prev) % 2 := by omega

theorem barcode_degree_one_odd (c n prev : ℕ)
    (hc : c % 2 = 0) (hp : prev % 2 = 0)
    (hs : c = 1+n+prev) : n % 2 = 1 := by omega

theorem barcode_degree_two_even (c n prev : ℕ)
    (hc : c % 2 = 0) (hp : prev % 2 = 1)
    (hs : c = 1+n+prev) : n % 2 = 0 := by omega

/-- A regular action level after exactly one essential birth has an
odd number of active finite intervals. -/
theorem barcode_active_odd (c completed active : ℕ)
    (hc : c % 2 = 0) (hs : c = 2*completed+active+1) :
    active % 2 = 1 := by omega

/-- Reflection about half the enclosed area fixes an interval
precisely when its endpoints sum to that area. -/
theorem barcode_reflection_fixed (A b d : ℝ) :
    (b = A-d ∧ d = A-b) ↔ b+d=A := by
  constructor
  · rintro ⟨hb, hd⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩

theorem barcode_centered_interval (A b d : ℝ)
    (h : b+d=A) (hlt : b < d) :
    0 < (d-b)/2 ∧ b = A/2-(d-b)/2 ∧ d = A/2+(d-b)/2 := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A pair of action derivatives lying in the same radius range
has difference at most the radius spread. -/
theorem barcode_radius_spread (x y m M : ℝ)
    (hx : m ≤ x ∧ x ≤ M) (hy : m ≤ y ∧ y ≤ M) :
    |x-y| ≤ M-m := by
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem barcode_angular_budget (beta left right : ℝ)
    (hl : beta ≤ left) (hr : beta ≤ right) :
    beta ≤ min left right ∧ 2*beta ≤ left+right := by
  exact ⟨le_min hl hr,by linarith⟩

/-- Threshold measure estimate, with the integral bound supplied
separately by the geometric argument. -/
theorem barcode_spread_measure (e T R q s : ℝ)
    (hq : q < R) (h : 2*e ≤ R*s+q*(T-s)) :
    (2*e-T*q)/(R-q) ≤ s := by
  apply (div_le_iff₀ (sub_pos.mpr hq)).2
  nlinarith only [h]

/-- A lower bound on boundary depth together with the two angular
budgets gives a lower bound on integrated spread. -/
theorem barcode_collapse_budget (e sigma beta left right : ℝ)
    (he : e ≤ beta+sigma) (hl : beta ≤ left) (hr : beta ≤ right) :
    2*(e-sigma) ≤ left+right := by linarith

/-- A small half-disk image loop cannot have nonzero covering
degree if the enclosed interior has a fixed area lower bound. -/
theorem barcode_halfdisk_cover_exclusion (E A disk : ℝ)
    (h : E < A-disk) : ¬ A-disk ≤ E := by linarith

end SquarePeg
