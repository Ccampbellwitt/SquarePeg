import SquarePeg.DefectBridge

namespace SquarePeg

noncomputable def secantSlope (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f b-f a)/(b-a)

theorem secant_sub (F G : ℝ → ℝ) (a b : ℝ) :
    secantSlope (fun x => F x-G x) a b =
      secantSlope F a b-secantSlope G a b := by
  unfold secantSlope
  rw [← sub_div]
  congr 1
  ring

theorem secant_lower (F : ℝ → ℝ) (a b K : ℝ)
    (hab : a < b)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|) :
    -K ≤ secantSlope F a b := by
  unfold secantSlope
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  have h := hF b a
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  linarith only [(abs_le.mp h).1]

theorem ordered_secant_noncollapse (F G : ℝ → ℝ)
    (a w : ℕ → ℝ) (C K J : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n, 0 < w n)
    (ha : ∀ n, a (n+1) < a n)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|)
    (hG : ∀ x y, |G x-G y| ≤ J*|x-y|)
    (hmonoF : ∀ x y z, x < y → y < z →
      secantSlope F x y ≤ secantSlope F y z)
    (hmonoG : ∀ x y z, x < y → y < z →
      secantSlope G x y ≤ secantSlope G y z)
    (hstep : ∀ n, w n ≤ w (n+1)*(1+C*
      |secantSlope (fun x => F x-G x) (a (n+2)) (a (n+1)) -
       secantSlope (fun x => F x-G x) (a (n+1)) (a n)|))
    (hlim : Filter.Tendsto w Filter.atTop (nhds 0)) : False := by
  apply bv_potential_noncollapse w
    (fun n => secantSlope F (a (n+1)) (a n))
    (fun n => secantSlope G (a (n+1)) (a n))
    C (-K) (-J) hC hw
  · intro n
    exact hmonoF _ _ _ (ha (n+1)) (ha n)
  · intro n
    exact hmonoG _ _ _ (ha (n+1)) (ha n)
  · intro n
    exact secant_lower F _ _ K (ha n) hF
  · intro n
    exact secant_lower G _ _ J (ha n) hG
  · intro n
    have h := hstep n
    rw [secant_sub, secant_sub] at h
    exact h
  · exact hlim

end SquarePeg


namespace SquarePeg

/-- The area bound for a chord-closed arc, after comparison
with a simple crosscut in a disk of radius r. The crosscut
term is bounded by r times its length divided by two. -/
theorem crosscut_area_detour_bound (a r len : ℝ)
    (hr : 0 < r)
    (h : a ≤ Real.pi * r^2 + r * len / 2) :
    2 * (a - Real.pi * r^2) / r ≤ len := by
  apply (div_le_iff₀ hr).2
  linarith only [h]

/-- A concentration larger than twice the disk area forces
a positive inverse-radius detour length. -/
theorem crosscut_area_inverse_radius (a r len : ℝ)
    (hr : 0 < r)
    (ha : 2 * Real.pi * r^2 ≤ a)
    (h : a ≤ Real.pi * r^2 + r * len / 2) :
    a / r ≤ len := by
  apply (div_le_iff₀ hr).2
  linarith only [ha,h]

/-- The error from two short transverse paths and a thin
sector area can be made small independently of the arc length. -/
theorem conformal_sector_primitive_error (err area l1 l2 M eps : ℝ)
    (hM : 0 ≤ M) (heps : 0 ≤ eps)
    (harea : area ≤ eps)
    (hl1 : M * l1 ≤ eps) (hl2 : M * l2 ≤ eps)
    (h : |err| ≤ area + M*l1 + M*l2) :
    |err| ≤ 3*eps := by
  linarith only [h,harea,hl1,hl2]

end SquarePeg


namespace SquarePeg

/-- Area comparison on consecutive collar sectors telescopes.
The middle bridge terms disappear, irrespective of their size. -/
theorem mixed_collar_two_sector_telescope
    (a1 a2 b1 b2 j0 j1 j2 e1 e2 : ℝ)
    (h1 : a1-b1+j1-j0=e1)
    (h2 : a2-b2+j2-j1=e2) :
    (a1+a2)-(b1+b2)+j2-j0=e1+e2 := by
  linarith only [h1,h2]

/-- A disjoint-area budget and only the two endpoint bridge
terms control the resulting signed integral discrepancy. -/
theorem mixed_collar_endpoint_budget (a b j0 j1 e area eps : ℝ)
    (he : |e| ≤ area)
    (h0 : |j0| ≤ eps) (h1 : |j1| ≤ eps)
    (h : a-b+j1-j0=e) :
    |a-b| ≤ area+2*eps := by
  obtain ⟨hel,heu⟩ := abs_le.mp he
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  exact abs_le.mpr ⟨by linarith only [h,hel,h0l,h1u],
    by linarith only [h,heu,h0u,h1l]⟩

/-- Removing at most two end pieces of a concatenation preserves
a small total increment if the middle portion is controlled. -/
theorem mixed_collar_partial_piece_budget (a b c E h : ℝ)
    (ha : |a| ≤ h) (hb : |b| ≤ E) (hc : |c| ≤ h) :
    |a+b+c| ≤ E+2*h := by
  obtain ⟨hal,hau⟩ := abs_le.mp ha
  obtain ⟨hbl,hbu⟩ := abs_le.mp hb
  obtain ⟨hcl,hcu⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith only [hal,hbl,hcl],
    by linarith only [hau,hbu,hcu]⟩

end SquarePeg
