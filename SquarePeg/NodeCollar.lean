import SquarePeg.NodeBarrier

/-!
# Gluing the scalar tests on the punctured disk

In the annular chart, x and y are momenta conjugate to the logarithmic
radius s and polar angle. The function n is the squared Cartesian
momentum, given by (x²+y²) exp(-2s). We check the three tests used
by disk_exclusion in both transition regions.
-/

noncomputable section
namespace SquarePeg.PegScale.Node
open Real Set

structure Test (x y n dx dy dn : ℝ) : Prop where
  axial : -x^2 ≤ x*dx
  drift : dy ≤ -y
  normal : x = 0 → 0 ≤ y → -2*n ≤ dn

theorem Rates.test {u v p q b d e w z a f : ℝ} (V : Rates u v p q b 0 d e w z)
    (hp : normP p q ≠ 0) (pd : pole u v p q d ≠ 0) (pe : pole u v p q e ≠ 0)
    (dw : w = weight u v p q d a) (ez : z = weight u v p q e f)
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hb : a+f ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Test (dotP u v p q) (crossP u v p q) (normP p q)
      (V.du*p + u*V.dp + V.dv*q + v*V.dq)
      (V.du*q + u*V.dq - V.dv*p - v*V.dp)
      (2*(p*V.dp+q*V.dq)) := by
  have hw : 0 ≤ w := dw ▸ nonneg_weight ha
  have hz : 0 ≤ z := ez ▸ nonneg_weight hf
  constructor
  · rw [V.dot_rate hp]
    have c := add_nonneg (mul_nonneg hw hd) (mul_nonneg hz he)
    linarith [mul_nonneg c (sq_nonneg (dotP u v p q))]
  · rw [V.drift hp pd pe dw ez]
    linarith
  · intro _ hy
    linarith [V.lower_bound hw hz hd he hy]

def radial (s x y : ℝ) := exp (-2*s)*(x^2+y^2)

def radialRate (s x y ds dx dy : ℝ) :=
  2*exp (-2*s)*(x*dx+y*dy-ds*(x^2+y^2))

theorem radial_deriv {s x y : ℝ → ℝ} {ds dx dy t : ℝ}
    (hs : HasDerivAt s ds t) (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun v => radial (s v) (x v) (y v))
      (radialRate (s t) (x t) (y t) ds dx dy) t := by
  unfold radial radialRate
  simp only [pow_two]
  convert ((hs.const_mul (-2)).exp.mul ((hx.mul hx).add (hy.mul hy))) using 1
  ring

/-- A criterion in a cylindrical chart. Only the radial velocity on the
positive transverse ray is tested. -/
theorem cylindrical {s x y ds dx κ : ℝ} (hk : 0 ≤ κ) (hx : -x^2 ≤ x*dx)
    (hy : x = 0 → 0 ≤ y → ds*(x^2+y^2) ≤ -κ*y) :
    Test x y (radial s x y) dx (-y-κ) (radialRate s x y ds dx (-y-κ)) := by
  refine ⟨hx, sub_le_self _ hk, ?_⟩
  intro h g
  have j := hy h g
  unfold radial radialRate
  subst x
  nlinarith [mul_le_mul_of_nonneg_left j (exp_pos (-2*s)).le]

/-- The transition to the chosen angular density at the face. The
angular value h is the actual coefficient at the point. -/
theorem angular_test {s x y b c f κ h : ℝ}
    (hk : 0 ≤ κ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : x*f ≤ 0)
    (hh : x = 0 → 0 ≤ y → κ ≤ h) (p : x^2+y^2 ≠ 0) :
    Test x y (radial s x y) (-x-b*c*f) (-y-κ)
      (radialRate s x y (-h*y/(x^2+y^2)) (-x-b*c*f) (-y-κ)) := by
  apply cylindrical hk
  · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb hc) hf]
  intro j u
  rw [div_mul_cancel₀ _ p]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (hh j u)) u

/-- The cutoff from the linear expression to the pure angular one. The
sign of the small argument correction is the sign of x. -/
theorem linear_transition {s x y d₁ d₂ v₁ v₂ κ t c z : ℝ}
    (hk : 0 ≤ κ) (hc : c ≤ 0) (hz : 0 ≤ z) (ht : 0 ≤ x*t)
    (h₁ : -x^2 ≤ x*d₁) (h₂ : -x^2 ≤ x*d₂)
    (p₁ : x = 0 → 0 ≤ y → v₁*(x^2+y^2) ≤ -κ*y)
    (p₂ : x = 0 → 0 ≤ y → v₂*(x^2+y^2) ≤ -κ*y)
    (hu : z ≤ 1) :
    Test x y (radial s x y) (z*d₁+(1-z)*d₂-c*t) (-y-κ)
      (radialRate s x y (z*v₁+(1-z)*v₂) (z*d₁+(1-z)*d₂-c*t) (-y-κ)) := by
  apply cylindrical hk
  · linarith [mul_le_mul_of_nonneg_left h₁ hz,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu),
      mul_nonpos_of_nonpos_of_nonneg hc ht]
  intro j g
  linarith [mul_le_mul_of_nonneg_left (p₁ j g) hz,
    mul_le_mul_of_nonneg_left (p₂ j g) (sub_nonneg.mpr hu)]

/-- This criterion allows an arbitrary choice of charts at the individual
times, including infinitely many chart changes. -/
theorem no_disk_limit {l t : ℝ} {x y n : ℝ → ℝ} (lt : l ≤ t)
    (cx : ContinuousOn x (Icc l t)) (cy : ContinuousOn y (Icc l t))
    (cn : ContinuousOn n (Icc l t)) (pn : 0 < n l)
    (flow : ∀ s ∈ Ioo l t, ∃ dx dy dn,
      Test (x s) (y s) (n s) dx dy dn ∧
      HasDerivAt x dx s ∧ HasDerivAt y dy s ∧ HasDerivAt n dn s) :
    ¬ (x t = 0 ∧ y t = 0 ∧ n t = 0) := by
  rintro ⟨xt,yt,nt⟩
  refine (disk_exclusion lt cx cy cn pn ?_ ?_ ?_ xt yt).ne' nt
  · intro s hs
    obtain ⟨dx,_,_,k,p,_⟩ := flow s hs
    exact ⟨dx,k.axial,p⟩
  · intro s hs
    obtain ⟨_,dy,_,k,_,p,_⟩ := flow s hs
    exact ⟨dy,k.drift,p⟩
  · intro s hs j g
    obtain ⟨_,_,dn,k,_,_,p⟩ := flow s hs
    exact ⟨dn,k.normal j g,p⟩

end SquarePeg.PegScale.Node
