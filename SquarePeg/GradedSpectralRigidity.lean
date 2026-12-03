import SquarePeg.QuotientMonodromy

namespace SquarePeg

/-! Graded quotient filling estimates and numerical supports for the
variational/capacity research. Full Floer realizations remain hypotheses. -/

/-- Correcting an ordinary cycle by a quotient filling leaves the
second-coordinate cycle (signed version, valid in any additive group). -/
theorem graded_correct_cycle {C : Type*} [AddCommGroup C]
    (D V : C →+ C) (x y w : C)
    (hcomm : ∀ z, D (V z) = V (D z))
    (hw : D w = x) (hy : D y = V x) :
    D (y - V w) = 0 := by
  rw [map_sub, hcomm, hw, hy, sub_self]

/-- A lift with a quotient filling is an ordinary cycle in
characteristic two. -/
theorem graded_lift_cycle {C : Type*} [AddCommGroup C]
    (D V : C →+ C) (x y : C)
    (hx : D x = 0) (hy : D y = V x)
    (hc : V x + V x = 0) :
    (D x, V x + D y) = (0, 0) := by
  rw [hx, hy, hc]

/-- If the filling has no end-changing component, its ordinary
boundary equals the localized chain. -/
theorem graded_local_boundary {C : Type*} [AddCommGroup C]
    (D V : C →+ C) (x w : C)
    (hw : D w = x) (hv : V w = 0) :
    (D w, V w + D 0) = (x, 0) := by
  rw [hw, hv, map_zero, add_zero]

/-- The degree-two essential class cannot be recovered from a cheap
quotient filling when its ordinary level lies below the quotient level.
The essential-minimality premise is supplied by the long exact sequence. -/
theorem graded_upper_class_filling {C : Type*} [AddCommGroup C]
    (D V : C →+ C) (F : C → ℝ) (x y w : C) (a q e : ℝ)
    (haq : a < q) (hy : F y ≤ a) (hw : D w = x)
    (hmax : ∀ u v, F (u+v) ≤ max (F u) (F v))
    (hdrop : F (V w) ≤ F w-e)
    (hessential : ∀ z, D z=x → q ≤ F (y+V z)) :
    q+e ≤ F w := by
  have h := le_trans (hessential w hw) (hmax y (V w))
  have hv : q ≤ F (V w) := by
    by_contra hn
    have ht : max (F y) (F (V w)) < q :=
      max_lt_iff.mpr ⟨lt_of_le_of_lt hy haq, lt_of_not_ge hn⟩
    exact (not_lt_of_ge h) ht
  linarith

/-- The degree-zero obstruction: a cheap lift of an essential
quotient class would contradict the higher ordinary action level. -/
theorem graded_lower_class_filling {C : Type*} [AddCommGroup C]
    (F : C → ℝ) (x y : C) (q a : ℝ)
    (hqa : q < a) (hx : F x ≤ q)
    (hessential : a ≤ max (F x) (F y)) :
    a ≤ F y := by
  by_contra hn
  have ht : max (F x) (F y) < a :=
    max_lt_iff.mpr ⟨lt_of_le_of_lt hx hqa, lt_of_not_ge hn⟩
  exact (not_lt_of_ge hessential) ht

theorem graded_degree_two_depth (a q e beta filling : ℝ)
    (hl : q+e ≤ filling) (hu : filling ≤ a+beta) :
    e+q-a ≤ beta := by linarith

theorem graded_degree_zero_depth (a q e beta filling : ℝ)
    (hl : a ≤ filling) (hu : filling ≤ q-e+beta) :
    e+a-q ≤ beta := by linarith

/-- A nonnegative discrepancy is bounded by the excess graded depth. -/
theorem graded_positive_part (gap beta e : ℝ)
    (hgap : 0 ≤ gap) (h : 0 < gap → e+gap ≤ beta) :
    gap ≤ max 0 (beta-e) := by
  by_cases hp : 0 < gap
  · exact le_trans (by linarith [h hp] : gap ≤ beta-e) (le_max_right _ _)
  · have hz : gap=0 := by linarith
    rw [hz]
    exact le_max_left _ _

theorem graded_spectral_equal (gap beta e : ℝ)
    (hgap : 0 ≤ gap) (hb : beta ≤ e)
    (h : 0 < gap → e+gap ≤ beta) : gap=0 := by
  by_contra hn
  have hp : 0 < gap := lt_of_le_of_ne hgap (Ne.symm hn)
  linarith [h hp]

theorem graded_gap_budget (a1 a2 q1 q2 b0 b2 e : ℝ)
    (hq : e ≤ q2-q1)
    (h0 : a1-q1 ≤ max 0 (b0-e))
    (h2 : q2-a2 ≤ max 0 (b2-e)) :
    e-max 0 (b0-e)-max 0 (b2-e) ≤ a2-a1 := by linarith

theorem graded_dual_gap_positive (a1 a2 beta e : ℝ)
    (he : 0 < e) (hb : beta < 3*e/2)
    (h : e-2*max 0 (beta-e) ≤ a2-a1) : 0 < a2-a1 := by
  by_cases hbe : beta ≤ e
  · rw [max_eq_left (sub_nonpos.mpr hbe)] at h
    linarith
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hbe))] at h
    linarith

theorem graded_interval_length (a q e b d : ℝ)
    (hb : b ≤ a) (hd : q+e ≤ d) : q+e-a ≤ d-b := by linarith

theorem graded_window_separation (l u e a b : ℝ)
    (hlu : u-l < e) (ha : a ≤ u) (hb : l ≤ b) :
    ¬ e ≤ a-b := by linarith

theorem graded_central_bar (A e b d : ℝ)
    (hc : b+d=A) (hl : e ≤ d-b) :
    b ≤ (A-e)/2 ∧ (A+e)/2 ≤ d := by
  exact ⟨by linarith, by linarith⟩

theorem graded_bar_perturbation (A e b d bp dp eta : ℝ)
    (hc : b+d=A) (hl : e ≤ d-b)
    (hb : |bp-b| ≤ eta) (hd : |dp-d| ≤ eta) :
    e-2*eta ≤ dp-bp ∧ |(bp+dp)/2-A/2| ≤ eta := by
  have hb' := abs_le.mp hb
  have hd' := abs_le.mp hd
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [hb'.1,hb'.2,hd'.1,hd'.2]

/-- An odd integer difference of positive ordered lattice endpoints
is at least one, once the integer order is known. -/
theorem graded_lattice_length (A eps b d : ℝ) (m n : ℤ)
    (hA : 0 ≤ A) (hmn : m < n)
    (hb : |b-(m:ℝ)*A| ≤ eps)
    (hd : |d-(n:ℝ)*A| ≤ eps) : A-2*eps ≤ d-b := by
  have hi : m+1 ≤ n := by omega
  have hr : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hi
  have hh := mul_le_mul_of_nonneg_right hr hA
  have hb' := abs_le.mp hb
  have hd' := abs_le.mp hd
  linarith [hb'.2,hd'.1]

theorem graded_neck_budget (D N mu B : ℝ)
    (hmu : 0 < mu) (h : 2*D ≤ 2*N/mu+Real.sqrt (B*N))
    (hs : 2*N/mu ≤ D) : D ≤ Real.sqrt (B*N) := by linarith

theorem graded_thin_slice (T v ell c : ℝ)
    (hT : 0 ≤ T) (he : 0 ≤ c*ell)
    (hv : v ≤ c*ell/4)
    (h : c*ell ≤ Real.sqrt T+2*v) :
    (c*ell)^2/4 ≤ T := by
  have hs : c*ell/2 ≤ Real.sqrt T := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hs)
    (add_nonneg (Real.sqrt_nonneg T) (show 0 ≤ c*ell/2 by linarith))
  nlinarith only [hp, Real.sq_sqrt hT]

theorem graded_dyadic_budget (E m q lam : ℝ)
    (hm : 0 < m) (h : q*(lam^2/(4*m)) ≤ E) :
    q*lam^2/4 ≤ m*E := by
  have h' : q*lam^2/(4*m) ≤ E := by
    calc
      _ = q*(lam^2/(4*m)) := by ring
      _ ≤ E := h
  have hh := (div_le_iff₀ (show 0 < 4*m by positivity)).mp h'
  nlinarith only [hh]

/-- A finite balanced action equation eliminates the vertex primitive. -/
theorem graded_balance_action {ι : Type*} (s : Finset ι)
    (c v m : ι → ℝ) (a A : ℝ)
    (hc : ∑ j ∈ s, c j = 1)
    (hv : ∑ j ∈ s, c j*v j = 0)
    (ha : ∀ j ∈ s, a=v j+m j*A) :
    a = A*(∑ j ∈ s, c j*m j) := by
  calc
    a = (∑ j ∈ s, c j)*a := by rw [hc, one_mul]
    _ = ∑ j ∈ s, c j*a := by rw [Finset.sum_mul]
    _ = ∑ j ∈ s, (c j*v j+(c j*m j)*A) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ha j hj]
      ring
    _ = A*(∑ j ∈ s, c j*m j) := by
      rw [Finset.sum_add_distrib, hv, zero_add, ← Finset.sum_mul]
      ring

theorem graded_transport_cluster (T rho imbalance : ℝ)
    (hr : 0 < rho) (h : imbalance*rho ≤ T) :
    imbalance ≤ T/rho := (le_div_iff₀ hr).2 h

theorem graded_transport_scale (T b d : ℝ)
    (hd : 0 < d) (h : b*d ≤ T) :
    b ≤ T/d := (le_div_iff₀ hd).2 h

theorem graded_variational_exclusion (err kappa : ℝ)
    (h : err < kappa) : ¬ kappa ≤ err := not_le_of_gt h

theorem graded_penalty_boundary (f f0 eta T : ℝ)
    (he : 0 < eta) (hT : 0 < T) (hf : f ≤ f0+eta) :
    f-(2*eta/T^2)*T^2 < f0 := by
  have ht : T^2 ≠ 0 := pow_ne_zero _ (ne_of_gt hT)
  rw [div_mul_cancel₀ _ ht]
  linarith

theorem graded_angular_persistence (R len m eta : ℝ)
    (h : m < R^2) (hp : R^2*len ≤ m*len+2*eta) :
    len ≤ 2*eta/(R^2-m) := by
  apply (le_div_iff₀ (sub_pos.mpr h)).2
  nlinarith only [hp]

theorem graded_crowding_bracket (a eta l r : ℝ)
    (hl : a-eta ≤ l) (hr : r ≤ a+eta) :
    0 ≤ l-(a-eta) ∧ r-(a+eta) ≤ 0 := by
  exact ⟨by linarith, by linarith⟩

theorem graded_action_isolation (a b delta : ℝ)
    (h : delta ≤ |a-b|) : delta ≤ |b-a| := by rwa [abs_sub_comm]

theorem graded_switching_depth (eps f : ℝ)
    (he : 0 ≤ eps) (hf : |f| ≤ eps) :
    eps ≤ 2*eps-|f| ∧ 2*eps-|f| ≤ 2*eps := by
  exact ⟨by linarith, by linarith [abs_nonneg f]⟩

theorem graded_gap_switching (A a f : ℝ) :
    (A-a+|f|)-(a-|f|)=A-2*a+2*|f| := by ring

end SquarePeg
