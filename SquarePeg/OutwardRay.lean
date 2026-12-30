import SquarePeg.RadialReach
import SquarePeg.MirrorLoop

/-! An outward ray at a farthest observer. The observer is M on the
positive real axis. The input turn V is in degrees, the constructed
argument of the prediction is in radians. -/
noncomputable section
namespace SquarePeg.OutwardRay
open Set Real AlignedIncidence RadialReach

variable {K : Type*} [MetricSpace K] {M : ℝ}

/-- The opposite mark is strictly to the left of the support line.
The two ends of AS may both be farthest. -/
theorem left_of_support (d : Passage K) (top : ∀ z ∈ marks d, ‖z‖ ≤ M) (k : K) :
    (d.C k).re < M := by
  have a := top (d.A k) (Or.inl (mem_range_self k))
  have s := top (d.S k) (Or.inr (Or.inr (Or.inl (mem_range_self k))))
  have hm := (norm_nonneg _).trans a
  have h := norm_sq_strict _ _ _ (d.middle k)
  have hlt : ‖d.C k‖ ^ 2 < M ^ 2 := lt_of_lt_of_le h (max_le
    ((sq_le_sq₀ (norm_nonneg _) hm).mpr a) ((sq_le_sq₀ (norm_nonneg _) hm).mpr s))
  exact (Complex.re_le_norm _).trans_lt ((sq_lt_sq₀ (norm_nonneg _) hm).mp hlt)

/-- The normalized lift at the observer M. -/
def angle (M : ℝ) (c : ℂ) (v : ℝ) : ℝ :=
  π + Complex.arg ((M : ℂ) - c) - v * π / 180

private theorem left_re {c : ℂ} (h : c.re < M) : 0 < ((M : ℂ) - c).re := by
  rw [Complex.sub_re, Complex.ofReal_re]
  exact sub_pos.mpr h

theorem angle_exp {c q : ℂ} {v : ℝ} (h : c.re < M)
    (phase : Circle.exp (v * π / 180) =
      bearing (c - (M : ℂ)) / bearing (q - (M : ℂ))) :
    Circle.exp (angle M c v) = bearing (q - (M : ℂ)) := by
  have nz : (M : ℂ) - c ≠ 0 := by
    intro e
    have p := left_re h
    rw [e,Complex.zero_re] at p
    exact lt_irrefl _ p
  have neg : Circle.exp π = bearing (-1) := by
    apply Circle.ext
    rw [Circle.coe_exp,Complex.exp_pi_mul_I]
    have rad : (‖(-1 : ℂ)‖ : ℂ) * (bearing (-1) : ℂ) = -1 :=
      Complex.norm_mul_exp_arg_mul_I _
    simpa using rad.symm
  rw [angle, Circle.exp_sub, Circle.exp_add, neg, phase]
  change bearing (-1) * bearing ((M : ℂ) - c) /
    (bearing (c - (M : ℂ)) / bearing (q - (M : ℂ))) = bearing (q - (M : ℂ))
  rw [← Mirror.bearing_mul (by simp) nz, neg_one_mul, neg_sub, div_div_cancel]

variable {C Q : K → ℂ} {V : K → ℝ}

theorem angle_continuous (cc : Continuous C) (cv : Continuous V)
    (left : ∀ k, (C k).re < M) :
    Continuous (fun k => angle M (C k) (V k)) := by
  have cf : Continuous (fun k => (M : ℂ) - C k) := continuous_const.sub cc
  have ca : Continuous (fun k => Complex.arg ((M : ℂ) - C k)) :=
    continuous_iff_continuousAt.mpr fun k =>
      (Complex.continuousAt_arg
        (Or.inl (left_re (left k)) : (M : ℂ) - C k ∈ Complex.slitPlane)).comp
          (f := fun k => (M : ℂ) - C k) (x := k) cf.continuousAt
  exact (continuous_const.add ca).sub ((cv.mul continuous_const).div_const _)

/-- The high and low turns force opposite signs of the same lift. -/
theorem angle_signs {c z : ℂ} {v w : ℝ} (hc : c.re < M) (hz : z.re < M)
    (lo : v ≤ 90) (hi : 270 ≤ w) :
    0 < angle M c v ∧ angle M z w < 0 := by
  have a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (left_re hc)))
  have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (left_re hz)))
  unfold angle
  constructor
  · linarith only [a.1, mul_le_mul_of_nonneg_right lo Real.pi_pos.le]
  · linarith only [b.2, mul_le_mul_of_nonneg_right hi Real.pi_pos.le]

/-- If the low prediction is also behind the line and the high turn
reaches 360 degrees, the readings straddle the entire outer semicircle. -/
theorem semicircle_bounds {c z q : ℂ} {v w : ℝ}
    (hc : c.re < M) (hz : z.re < M) (hq : q.re < M)
    (phase : Circle.exp (v * π / 180) =
      bearing (c - (M : ℂ)) / bearing (q - (M : ℂ)))
    (lo : v ≤ 90) (hi : 360 ≤ w) :
    π / 2 < angle M c v ∧ angle M z w < -(π / 2) := by
  constructor
  · have pos := (angle_signs hc hz lo (show 270 ≤ w by linarith)).1
    by_contra! h
    have cos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) h
    have rad : (‖q - (M : ℂ)‖ : ℂ) * (bearing (q - (M : ℂ)) : ℂ) = q - (M : ℂ) :=
      Complex.norm_mul_exp_arg_mul_I _
    have eq := congrArg Complex.re rad
    rw [← angle_exp hc phase, Complex.re_ofReal_mul, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.sub_re, Complex.ofReal_re] at eq
    linarith only [eq, hq, mul_nonneg (norm_nonneg (q - (M : ℂ))) cos]
  · have b := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (left_re hz)))
    unfold angle
    linarith only [b.2, mul_le_mul_of_nonneg_right hi Real.pi_pos.le]

/-- Every angle between the two readings is realized on the original
connected base. No path lifting or simple roots are assumed. -/
theorem ray_at_angle [PreconnectedSpace K] (cc : Continuous C) (cv : Continuous V)
    (left : ∀ k, (C k).re < M) (miss : ∀ k, Q k ≠ (M : ℂ))
    (phase : ∀ k, Circle.exp (V k * π / 180) =
      bearing (C k - (M : ℂ)) / bearing (Q k - (M : ℂ)))
    (a b : K) {θ : ℝ} (ha : angle M (C a) (V a) ≤ θ)
    (hb : θ ≤ angle M (C b) (V b)) :
    ∃ k : K, ∃ t : ℝ, 0 < t ∧ Q k = (M : ℂ) + (t : ℂ) * (Circle.exp θ : ℂ) := by
  obtain ⟨k,hk⟩ := intermediate_value_univ a b (angle_continuous cc cv left)
    (show θ ∈ Icc _ _ from ⟨ha,hb⟩)
  change angle M (C k) (V k) = θ at hk
  have dir := angle_exp (left k) (phase k)
  rw [hk] at dir
  refine ⟨k, ‖Q k - (M : ℂ)‖, norm_pos_iff.mpr (sub_ne_zero.mpr (miss k)), ?_⟩
  have rad (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z :=
    Complex.norm_mul_exp_arg_mul_I _
  rw [dir, rad]
  ring

/-- At the normalized maximum some prediction lies strictly farther
on the very same radial ray. -/
theorem outward_ray [PreconnectedSpace K] (cc : Continuous C) (cv : Continuous V)
    (left : ∀ k, (C k).re < M) (miss : ∀ k, Q k ≠ (M : ℂ))
    (phase : ∀ k, Circle.exp (V k * π / 180) =
      bearing (C k - (M : ℂ)) / bearing (Q k - (M : ℂ)))
    (low high : K) (lo : V low ≤ 90) (hi : 270 ≤ V high) :
    ∃ k : K, ∃ t : ℝ, 0 < t ∧ Q k = (M : ℂ) + (t : ℂ) := by
  have signs := angle_signs (left low) (left high) lo hi
  obtain ⟨k,t,ht,eq⟩ := ray_at_angle cc cv left miss phase high low signs.2.le signs.1.le
  exact ⟨k,t,ht,by simpa only [Circle.exp_zero,Circle.coe_one,mul_one] using eq⟩

/-- Application to the four marked projections, in the frame where the
farthest mark is the real number M. The turn bound here is stronger than
the 180-degree test used for strict support. -/
theorem marked_ray [PreconnectedSpace K] (d : Passage K)
    (top : ∀ z ∈ marks d, ‖z‖ ≤ M) (member : (M : ℂ) ∈ marks d)
    (miss : ∀ k, d.Q k ≠ (M : ℂ))
    (phase : ∀ k, Circle.exp (d.V (M : ℂ) k * π / 180) =
      bearing (d.C k - (M : ℂ)) / bearing (d.Q k - (M : ℂ)))
    (lo : d.V (M : ℂ) d.low ≤ 90)
    (hi : ∀ k, d.A k = (M : ℂ) ∨ d.S k = (M : ℂ) ∨ d.P k = (M : ℂ) →
      270 ≤ d.V (M : ℂ) k) :
    ∃ k : K, ∃ t : ℝ, 0 < t ∧ d.Q k = (M : ℂ) + (t : ℂ) := by
  have left := left_of_support d top
  have away : (M : ℂ) ∉ range d.C := by
    rintro ⟨k,e⟩
    have h := left k
    rw [e,Complex.ofReal_re] at h
    exact lt_irrefl _ h
  have high : ∃ k, 270 ≤ d.V (M : ℂ) k := by
    change (M : ℂ) ∈ range d.A ∨ (M : ℂ) ∈ range d.C ∨
      (M : ℂ) ∈ range d.S ∨ (M : ℂ) ∈ range d.P at member
    rcases member with ha | hc | hs | hp
    · obtain ⟨k,e⟩ := ha
      exact ⟨k,hi k (Or.inl e)⟩
    · exact (away hc).elim
    · obtain ⟨k,e⟩ := hs
      exact ⟨k,hi k (Or.inr (Or.inl e))⟩
    · obtain ⟨k,e⟩ := hp
      exact ⟨k,hi k (Or.inr (Or.inr e))⟩
  obtain ⟨j,hj⟩ := high
  exact outward_ray d.cc (d.cont _ away) left miss phase d.low j lo hj

/-- The part outside the supporting line is confined to a disk around
the observer, with radius controlled by the excess squared radius. -/
theorem cap_width {q : ℂ} {N : ℝ} (hm : 0 ≤ M) (right : M ≤ q.re)
    (bound : ‖q‖ ≤ N) : ‖q - (M : ℂ)‖ ≤ √(N ^ 2 - M ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have sq := (sq_le_sq₀ (norm_nonneg q) ((norm_nonneg q).trans bound)).mpr bound
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im] at sq ⊢
  linarith only [sq, mul_le_mul_of_nonneg_left right hm]

/-- At the 180 degree hit, side times clearance is at most the excess
of squared radii. This estimate allows a vanishing side. -/
theorem contact_gain {c r q : ℂ} (hit : Inside c r q) (bound : ‖c‖ ≤ ‖r‖) :
    ‖q-c‖ * ‖q-r‖ ≤ ‖q‖ ^ 2 - ‖r‖ ^ 2 := by
  obtain ⟨_, t, ht, hu, eq⟩ := hit
  have dist : ‖q-r‖ = (1-t) * ‖q-c‖ := by
    rw [show q-r = ((1-t : ℝ) : ℂ) * (q-c) by
      rw [eq,Complex.ofReal_sub,Complex.ofReal_one]
      ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu)]
  have iden : ‖r‖ ^ 2 =
      (1-t) * ‖c‖ ^ 2 + t * ‖q‖ ^ 2 - t * (1-t) * ‖q-c‖ ^ 2 := by
    rw [eq]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have sq := (sq_le_sq₀ (norm_nonneg c) (norm_nonneg r)).mpr bound
  rw [dist]
  apply le_of_mul_le_mul_left _ ht
  linarith only [iden, mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr hu.le)]

end SquarePeg.OutwardRay
