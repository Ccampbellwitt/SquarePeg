import SquarePeg.EnvelopeLocalWinding

namespace SquarePeg

/-! Finite supporting inequalities for crosscut multiplicity.
The identification of signed crossings with winding and crosscut
separation, and the analytic metric comparison, remain paper-level. -/

/-- Each signed contribution is at most one in absolute value. -/
theorem crosscut_signed_count {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) (h : ∀ i ∈ s, |f i| ≤ 1) :
    |∑ i ∈ s, f i| ≤ (s.card : ℤ) := by
  have hu : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (1 : ℤ) :=
    Finset.sum_le_sum (fun i hi => (abs_le.mp (h i hi)).2)
  have hl : (∑ i ∈ s, (-1 : ℤ)) ≤ ∑ i ∈ s, f i :=
    Finset.sum_le_sum (fun i hi => (abs_le.mp (h i hi)).1)
  simp at hu hl
  exact abs_le.mpr ⟨by omega, hu⟩

/-- Signed crossings of the entire supporting line cancel. -/
theorem crosscut_exterior_balance (B E : ℤ) (h : B+E=0) :
    |B|=|E| := by
  have he : E = -B := by omega
  rw [he, abs_neg]

/-- The disjoint crosscut length budget controls the number of
crosscuts whose lengths exceed a common minimum. -/
theorem crosscut_length_budget {ι : Type*} (s : Finset ι)
    (len : ι → ℝ) (μ L : ℝ)
    (hmin : ∀ i ∈ s, μ ≤ len i)
    (hbudget : (∑ i ∈ s, len i) ≤ L) :
    (s.card : ℝ)*μ ≤ L := by
  calc
    (s.card : ℝ)*μ = ∑ i ∈ s, μ := by simp
    _ ≤ ∑ i ∈ s, len i := Finset.sum_le_sum hmin
    _ ≤ L := hbudget

/-- A nonempty finite disjoint family has a member at most its
average length budget. -/
theorem crosscut_short_member {ι : Type*} (s : Finset ι)
    (len : ι → ℝ) (L : ℝ) (hne : s.Nonempty)
    (hbudget : (∑ i ∈ s, len i) ≤ L) :
    ∃ i ∈ s, len i ≤ L/(s.card : ℝ) := by
  by_contra! h
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  obtain ⟨j,hj⟩ := hne
  have hs : (∑ i ∈ s, L/(s.card : ℝ)) < ∑ i ∈ s, len i :=
    Finset.sum_lt_sum (fun i hi => (h i hi).le) ⟨j,hj,h j hj⟩
  have he : (∑ i ∈ s, L/(s.card : ℝ)) = L := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  linarith only [hs,hbudget,he]

/-- Squared distance from the far crosscut endpoint to the upper
vertex dominates the squared height plus squared crosscut length. -/
theorem crosscut_shadow_sq (L x ell : ℝ)
    (he : 0 ≤ ell) (hx : ell ≤ x) :
    L^2+ell^2 ≤ L^2+x^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ x+ell by linarith)]

/-- Normalized hull area bound, given strict triangle containment. -/
theorem crosscut_shadow_area (A ell L : ℝ)
    (he : 0 < ell) (hA : ell*L/2 < A) :
    L/(2*ell) < A/ell^2 := by
  apply (lt_div_iff₀ (sq_pos_of_pos he)).2
  calc
    L/(2*ell)*ell^2 = ell*L/2 := by field_simp <;> ring
    _ < A := hA

/-- A bounded-turning shadow and a short crosscut constrain the
possible winding multiplicity. -/
theorem crosscut_turning_multiplicity (K m ell L : ℝ)
    (he : 0 < ell) (hm : 0 ≤ m)
    (hshort : m*ell ≤ L)
    (hshadow : L^2+ell^2 < K^2*ell^2) :
    m^2 < K^2-1 := by
  have hL : 0 ≤ L := le_trans (mul_nonneg hm he.le) hshort
  have hsq : (m*ell)^2 ≤ L^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hshort)
      (show 0 ≤ L+m*ell by positivity)]
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg ell)
  nlinarith only [hsq,hshadow,hp]

/-- The two kinds of crossing runs each carry at most one unit
per run; the transition count is at least twice the absolute
winding difference minus one. -/
theorem crosscut_run_transitions (m B E T : ℕ)
    (hm : 0 < m) (hb : m ≤ B) (he : m ≤ E)
    (ht : T+1=B+E) : 2*m ≤ T+1 := by omega

/-- Each switch costs pi in angular variation, and the first
and last legs each cost pi/2. -/
theorem crosscut_angular_budget (m T k : ℝ)
    (ht : 2*m ≤ T+1)
    (hk : Real.pi/2+T*Real.pi+Real.pi/2 ≤ k) :
    2*Real.pi*m ≤ k := by
  have h := mul_le_mul_of_nonneg_right ht Real.pi_pos.le
  nlinarith only [h,hk]

/-- A short crosscut imposes a logarithmic radial cost. -/
theorem crosscut_narrow_log_budget (L ell x : ℝ)
    (hL : 0 < L) (hx : 0 < x) (hxe : x < ell) :
    2*Real.log (2*L/ell) ≤
      Real.log (L/x)+Real.log (L/(ell-x)) := by
  have he : 0 < ell := lt_trans hx hxe
  have hs : 0 < ell-x := sub_pos.mpr hxe
  have hp : 0 < x*(ell-x) := mul_pos hx hs
  have hprod : x*(ell-x) ≤ ell^2/4 :=
    envelope_split_crossing_product ell x
  have hrat : (2*L/ell)^2 ≤ (L/x)*(L/(ell-x)) := by
    rw [div_mul_div_comm]
    apply (le_div_iff₀ hp).2
    rw [div_pow]
    calc
      (2*L)^2 / ell^2 * (x*(ell-x)) =
          ((2*L)^2 * (x*(ell-x))) / ell^2 := by ring
      _ ≤ L*L := by
        apply (div_le_iff₀ (sq_pos_of_pos he)).2
        have hh := mul_le_mul_of_nonneg_left hprod (sq_nonneg (2*L))
        nlinarith only [hh]
  have hlog := Real.log_le_log (sq_pos_of_pos (div_pos (by positivity : 0 < 2*L) he)) hrat
  rw [Real.log_pow, Real.log_mul (ne_of_gt (div_pos hL hx))
    (ne_of_gt (div_pos hL hs))] at hlog
  simpa using hlog

/-- Euclidean detour through an exterior ray, given the two
elementary endpoint distance lower bounds. -/
theorem crosscut_exterior_detour (L u v : ℝ)
    (hu : L ≤ u) (hv : Real.sqrt 2*L ≤ v) :
    (1+Real.sqrt 2)*L ≤ u+v := by nlinarith only [hu,hv]

/-- Curvature -1 hyperbolic comparison, with the metric
comparison supplied externally. -/
theorem crosscut_hyperbolic_transfer (m k h : ℝ)
    (hk : 2*Real.pi*m ≤ k) (hh : k ≤ 2*h) :
    Real.pi*m ≤ h := by linarith

end SquarePeg
