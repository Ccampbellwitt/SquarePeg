import SquarePeg.EnvelopeCrosscuts

namespace SquarePeg

/-! Scalar and finite supports for local Hofer surgery, spectral
convergence, and two-ended Floer localization. No analytic or
Floer-theoretic bridge is asserted by these lemmas. -/

/-- Signed area bounded by the total area of finitely many lobes. -/
theorem localization_lobe_budget {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (A : ℝ) (h : ∀ i ∈ s, |w i| ≤ A) :
    |∑ i ∈ s, w i| ≤ (s.card : ℝ)*A := by
  have hu : (∑ i ∈ s, w i) ≤ ∑ i ∈ s, A :=
    Finset.sum_le_sum (fun i hi => (abs_le.mp (h i hi)).2)
  have hl : (∑ i ∈ s, -A) ≤ ∑ i ∈ s, w i :=
    Finset.sum_le_sum (fun i hi => (abs_le.mp (h i hi)).1)
  simp at hu hl
  exact abs_le.mpr ⟨by linarith only [hl], hu⟩

theorem localization_lobe_count (eps A n W : ℝ)
    (hA : 0 < A) (hg : eps ≤ |W|) (hw : |W| ≤ A*(n+1)) :
    eps/A-1 ≤ n := by
  have h : eps/A ≤ n+1 := (div_le_iff₀ hA).2 (by linarith only [hg,hw,mul_comm A (n+1)])
  linarith only [h]

/-- Winding sums for the two matchings differ by at most one. -/
theorem localization_common_winding (U V : ℝ) (h : |U-V| ≤ 1) :
    |U|-1 ≤ |V| := by
  -- Use the triangle inequality along U = (U-V)+V.
  have ht : |U| ≤ |U-V|+|V| := by
    have he : U-V+V=U := by ring
    simpa only [he] using abs_add_le (U-V) V
  linarith only [ht,h]

/-- Hyperbolic distance cost of a winding magnitude. -/
theorem localization_winding_distance (m d p : ℝ)
    (hp : 0 < p) (h : m ≤ 1+d/p) :
    p*(m-1) ≤ d := by
  have hh : m-1 ≤ d/p := by linarith only [h]
  have ht := (le_div_iff₀ hp).1 hh
  simpa only [mul_comm] using ht

/-- Abstract commutator norm estimate after conjugation invariance. -/
theorem localization_commutator_cost (C psi x y : ℝ)
    (hC : C ≤ x+y) (hx : x=psi) (hy : y=psi) :
    C ≤ 2*psi := by linarith

/-- Compose a displacement and spectral stability bound. -/
theorem localization_surgery_spectral (S D R L : ℝ)
    (hS : S ≤ 4*D) (hD : D ≤ 8*R*L) :
    S ≤ 32*R*L := by linarith

/-- Endpoint comparison transfers a reference spectral increment. -/
theorem localization_slope_transfer (a b a' b' c w eta : ℝ)
    (ha : |a-a'| ≤ 4*eta) (hb : |b-b'| ≤ 4*eta)
    (href : b'-a' ≥ 2*c*w) :
    b-a ≥ 2*c*w-8*eta := by
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1,href]

/-- A positive window turns the preceding increment into a slope. -/
theorem localization_slope_lower (inc c w eta : ℝ)
    (hw : 0 < w) (h : 2*c*w-8*eta ≤ inc) :
    (2*c*w-8*eta)/(2*w) ≤ inc/(2*w) := by
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Two spectral comparisons give a bound on a difference of
increments; useful for conformal-tail convergence. -/
theorem localization_increment_error (a b x y e : ℝ)
    (ha : |a-x| ≤ e) (hb : |b-y| ≤ e) :
    |(b-a)-(y-x)| ≤ 2*e := by
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1],
    by linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]⟩

/-- Pointwise energy estimate from equal-metric Floer terms and a
uniform lower metric bound, reduced to real scalars. -/
theorem localization_slice_energy (E x y lambda k v : ℝ)
    (hl : 0 ≤ lambda) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) (hv : 0 ≤ v)
    (he : lambda*(x^2+y^2)/2 ≤ E)
    (hxx : v ≤ x) (hyy : k ≤ y) :
    lambda*k*v ≤ E := by
  have hxy : x*y ≤ (x^2+y^2)/2 := by nlinarith only [sq_nonneg (x-y)]
  have h1 := mul_le_mul_of_nonneg_right hxx hy
  have h2 := mul_le_mul_of_nonneg_left hyy hv
  have h3 : k*v ≤ x*y := by nlinarith only [h1,h2]
  have h4 := mul_le_mul_of_nonneg_left (le_trans h3 hxy) hl
  calc
    lambda*k*v = lambda*(k*v) := by ring
    _ ≤ lambda*((x^2+y^2)/2) := h4
    _ = lambda*(x^2+y^2)/2 := by ring
    _ ≤ E := he

/-- Two disjoint crossings add their energy costs. -/
theorem localization_return_energy (E e out back : ℝ)
    (ho : e ≤ out) (hb : e ≤ back) (hE : out+back ≤ E) :
    2*e ≤ E := by linarith

/-- Any finite collection of complete excursions has a total cost. -/
theorem localization_excursion_count {ι : Type*} (s : Finset ι)
    (e : ι → ℝ) (cost E : ℝ)
    (h : ∀ i ∈ s, 2*cost ≤ e i)
    (hE : (∑ i ∈ s, e i) ≤ E) :
    (s.card : ℝ)*(2*cost) ≤ E :=
  crosscut_length_budget s e (2*cost) E h hE

/-- The total endpoint action and continuation correction must
exceed the excursion threshold if the strip escapes. -/
theorem localization_window_exclusion (E w B hbar : ℝ)
    (hE : E ≤ w+B) (hsmall : w+B < hbar) :
    ¬ hbar ≤ E := by linarith

/-- The integer dimension obstruction to a split exchanged by an
isomorphism, in a degree with odd total dimension one. -/
theorem localization_odd_dimension (p q : ℕ)
    (h : p=q) : p+q ≠ 1 := by omega

/-- Transverse modulus converts a macroscopic boundary value into a
pointwise lower bound across a fixed positive-width interval. -/
theorem localization_boundary_width (b x y : ℝ)
    (hx : b ≤ x) (hxy : |x-y| ≤ b/2) :
    b/2 ≤ y := by linarith only [hx,(abs_le.mp hxy).2]

/-- A bounded correction to a twist primitive only contributes
the prescribed error to an alternating sum. -/
theorem localization_twist_retains_gap (S c e : ℝ)
    (h : |S-c| ≤ e) (hc : 0 < c) (he : e ≤ c/2) :
    c/2 ≤ S := by linarith only [(abs_le.mp h).1,he]

end SquarePeg
