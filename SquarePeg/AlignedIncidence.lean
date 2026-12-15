import SquarePeg.AlignedGeometry
import SquarePeg.RelativePhase

/-!
# Moving interior reference points for exact triples

The chart can be any continuous injection of the plane taking the two
endpoints outside the open unit disk and the reference points inside it.
It need not preserve orientation. The family may have no paths.
-/

noncomputable section

namespace SquarePeg.AlignedIncidence

open RelativePhase

/-- Unit direction, used only away from zero. -/
def bearing (z : ℂ) : Circle := Circle.exp (Complex.arg z)

private theorem radial (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z :=
  Complex.norm_mul_exp_arg_mul_I z

private theorem bearing_eq {z : ℂ} (h : z ≠ 0) :
    (bearing z : ℂ) = z / (‖z‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).2
  rw [mul_comm, radial]

variable {X : Type*} [TopologicalSpace X]

theorem continuous_bearing {f : X → ℂ} (hf : Continuous f)
    (hne : ∀ x, f x ≠ 0) : Continuous (fun x => bearing (f x)) := by
  apply (continuous_induced_rng (f := fun u : Circle => (u : ℂ))).2
  change Continuous (fun x => (bearing (f x) : ℂ))
  simp_rw [bearing_eq (hne _)]
  exact hf.div (Complex.continuous_ofReal.comp hf.norm)
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x)))

/-- Viewed from a moving center, the direction from A to H in angular coordinates. -/
def phase (A H p : X → ℂ) (x : X) : Circle :=
  bearing (H x - p x) / bearing (A x - p x)

theorem continuous_phase {A H p : X → ℂ}
    (ha : Continuous A) (hh : Continuous H) (hp : Continuous p)
    (an : ∀ x, A x ≠ p x) (hn : ∀ x, H x ≠ p x) : Continuous (phase A H p) :=
  (continuous_bearing (hh.sub hp) (fun x => sub_ne_zero.mpr (hn x))).div'
    (continuous_bearing (ha.sub hp) (fun x => sub_ne_zero.mpr (an x)))

variable [CompactSpace X] {Z : Set X} {A H p : X → ℂ}

/-- Moving the center in the chart does not change relative essentiality. -/
private theorem inside_disk
    (ha : Continuous A) (hh : Continuous H) (hp : Continuous p)
    (a1 : ∀ x, 1 ≤ ‖A x‖) (h1 : ∀ x, 1 ≤ ‖H x‖) (p1 : ∀ x, ‖p x‖ < 1)
    (hz : ∀ x ∈ Z, H x = A x)
    (he : Essential Z (fun x => bearing (H x) / bearing (A x))) :
    Essential Z (phase A H p) := by
  let q := fun v : unitInterval × X => (v.1.val : ℂ) * p v.2
  have hq : Continuous q :=
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hp.comp continuous_snd)
  have ne (f : X → ℂ) (hf : ∀ x, 1 ≤ ‖f x‖) (v : unitInterval × X) : f v.2 ≠ q v := by
    have lt : ‖q v‖ < 1 := by
      dsimp [q]
      rw [norm_mul, Complex.norm_of_nonneg v.1.property.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) v.1.property.2) (p1 _)
    intro h
    rw [← h] at lt
    exact not_lt_of_ge (hf _) lt
  refine essential_homotopy he _
    (continuous_phase (ha.comp continuous_snd) (hh.comp continuous_snd) hq
      (ne A a1) (ne H h1)) 0 1 ?_ ?_ ?_
  · intro x
    simp [phase, q]
  · intro x
    simp [phase, q]
  · intro t x hx
    simp [phase, hz x hx]

/-- Transport a nonliftable chart phase to the physical plane. A hypothetical
lift in the plane interpolates between the two rays, including their radii.
Injectivity keeps this interpolation away from the charted reference point. -/
theorem moving_essential (φ : ℂ → ℂ) (hc : Continuous φ) (hi : Function.Injective φ)
    (ha : Continuous A) (hh : Continuous H) (hp : Continuous p)
    (a1 : ∀ x, 1 ≤ ‖φ (A x)‖) (h1 : ∀ x, 1 ≤ ‖φ (H x)‖)
    (p1 : ∀ x, ‖φ (p x)‖ < 1) (hz : ∀ x ∈ Z, H x = A x)
    (he : Essential Z (fun x => bearing (φ (H x)) / bearing (φ (A x)))) :
    Essential Z (phase A H p) := by
  have eh := inside_disk (hc.comp ha) (hc.comp hh) (hc.comp hp)
    a1 h1 p1 (fun x hx => congrArg φ (hz x hx)) he
  rintro ⟨l, hl, leq, lzero⟩
  have pos (f : X → ℂ) (hf : ∀ x, 1 ≤ ‖φ (f x)‖) (x : X) : 0 < ‖f x - p x‖ := by
    apply norm_pos_iff.mpr
    intro eq
    exact not_le_of_gt (p1 x) ((sub_eq_zero.mp eq) ▸ hf x)
  let r := fun v : unitInterval × X =>
    (1 - v.1.val) * ‖A v.2 - p v.2‖ + v.1.val * ‖H v.2 - p v.2‖
  have rp (v : unitInterval × X) : 0 < r v := by
    rcases v.1.property.1.eq_or_lt with h|h
    · simpa [r, ← h] using pos A a1 v.2
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr v.1.property.2) (norm_nonneg _)) (mul_pos h (pos H h1 _))
  let u := fun v : unitInterval × X =>
    Circle.exp (v.1.val * l v.2) * bearing (A v.2 - p v.2)
  let w := fun v : unitInterval × X => p v.2 + (r v : ℂ) * (u v : ℂ)
  have ht : Continuous (fun v : unitInterval × X => v.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hr : Continuous r :=
    ((continuous_const.sub ht).mul ((ha.sub hp).norm.comp continuous_snd)).add
      (ht.mul ((hh.sub hp).norm.comp continuous_snd))
  have hu : Continuous u :=
    (Circle.exp.continuous.comp (ht.mul (hl.comp continuous_snd))).mul
      ((continuous_bearing (ha.sub hp) (fun x => (norm_pos_iff.mp (pos A a1 x)))).comp
        continuous_snd)
  have hw : Continuous w := (hp.comp continuous_snd).add
    ((Complex.continuous_ofReal.comp hr).mul (continuous_subtype_val.comp hu))
  have wn (v : unitInterval × X) : φ (w v) ≠ φ (p v.2) := by
    intro e
    have h := hi e
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (rp v).ne') (u v).coe_ne_zero
      (add_eq_left.mp h)
  have w0 (x : X) : w (0,x) = A x := by
    simp only [w, r, u, show (0 : unitInterval).val = 0 from rfl, zero_mul, Circle.exp_zero, one_mul,
      sub_zero, add_zero, radial, add_sub_cancel]
  have w1 (x : X) : w (1,x) = H x := by
    simp only [w, r, u, show (1 : unitInterval).val = 1 from rfl, one_mul, sub_self, zero_mul, zero_add,
      leq, phase, div_mul_cancel, radial, add_sub_cancel]
  have wz (t : unitInterval) (x : X) (hx : x ∈ Z) : w (t,x) = A x := by
    simp only [w, r, u, hz x hx, lzero x hx, mul_zero, Circle.exp_zero, one_mul]
    rw [sub_mul, one_mul, sub_add_cancel, radial, add_sub_cancel]
  have hconst : Essential Z (fun _ => (1 : Circle)) := by
    refine essential_homotopy eh _
      (continuous_phase ((hc.comp ha).comp continuous_snd) (hc.comp hw)
        ((hc.comp hp).comp continuous_snd)
        (fun v h => not_le_of_gt (p1 v.2) (le_trans (a1 v.2) (le_of_eq (congrArg norm h)))) wn)
      1 0 ?_ ?_ ?_
    · intro x
      simp [phase, w1]
    · intro x
      simp [phase, w0]
    · intro t x hx
      simp [phase, wz t x hx, hz x hx]
  exact hconst ⟨fun _ => 0, continuous_const, fun _ => Circle.exp_zero, fun _ _ => rfl⟩

private theorem quarter_target (J : ℂ) (hJ : J ^ 2 = -1) (hj : J.re = 0) :
    ∃ ξ : Circle, ξ ≠ 1 ∧ (ξ : ℂ) = (-1-J) / (Real.sqrt 2 : ℂ) := by
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hjn : ‖J‖ ^ 2 = 1 := by rw [← norm_pow, hJ, norm_neg, norm_one]
  have hn : ‖-1 - J‖ = Real.sqrt 2 := by
    have h : ‖-1 - J‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_neg,
        Complex.normSq_one, Complex.normSq_eq_norm_sq J, hjn,
        neg_mul, one_mul, Complex.neg_re, Complex.conj_re, hj]
      norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), norm_nonneg (-1 - J)]
  refine ⟨bearing (-1-J), ?_, ?_⟩
  · intro heq
    have h := radial (-1-J)
    rw [heq, Circle.coe_one, mul_one, hn] at h
    have h' := congrArg Complex.re h
    simp [hj] at h'
    linarith
  · rw [bearing_eq (norm_pos_iff.mp (hn.symm ▸ hr : 0 < ‖-1 - J‖)), hn]

/-- For any continuous interior reference chosen on the configuration
space itself, both contacts occur at one parameter, on the original
family. The diagonal is quantitatively protected by the reference distance.
No hypothesis about winding labels or connected fibers is needed. -/
theorem moving_incidence (φ : ℂ → ℂ) (hc : Continuous φ) (hi : Function.Injective φ)
    (ha : Continuous A) (hh : Continuous H) (hp : Continuous p)
    (a1 : ∀ x, 1 ≤ ‖φ (A x)‖) (h1 : ∀ x, 1 ≤ ‖φ (H x)‖)
    (p1 : ∀ x, ‖φ (p x)‖ < 1) (hz : ∀ x ∈ Z, H x = A x)
    (he : Essential Z (fun x => bearing (φ (H x)) / bearing (φ (A x))))
    (B : X → ℂ) (J : ℂ) (hJ : J ^ 2 = -1) (hj : J.re = 0)
    (hleg : ∀ x, B x - H x = J * (H x - A x)) :
    ∃ x, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      A x = B x + (1 - J * t) * (p x - B x) ∧
      H x = B x + ((1 - J * t) / (1 - J)) * (p x - B x) ∧
      ‖B x - p x‖ < ‖A x - B x‖ ∧ ‖A x - B x‖ < Real.sqrt 2 * ‖B x - p x‖ ∧
      ‖B x - p x‖ = ‖A x - p x‖ + Real.sqrt 2 * ‖H x - p x‖ := by
  have sep (f : X → ℂ) (hf : ∀ x, 1 ≤ ‖φ (f x)‖) (x : X) : f x ≠ p x :=
    fun e => not_le_of_gt (p1 x) (e ▸ hf x)
  have h := moving_essential φ hc hi ha hh hp a1 h1 p1 hz he
  obtain ⟨ξ, hξ, hval⟩ := quarter_target J hJ hj
  obtain ⟨x, hx⟩ := hit h (continuous_phase ha hh hp (sep A a1) (sep H h1))
    (by intro z h; simp [phase, hz z h]) ξ hξ
  refine ⟨x, AlignedGeometry.synchronized _ _ _ _ _ hJ hj (hleg x)
    (sep A a1 x) (sep H h1 x) ?_⟩
  have hmul : bearing (H x - p x) = ξ * bearing (A x - p x) := by
    rw [← hx, phase, div_mul_cancel]
  have eq := congrArg (fun z : Circle => (z : ℂ)) hmul
  change (bearing (H x - p x) : ℂ) = (ξ : ℂ) * (bearing (A x - p x) : ℂ) at eq
  rw [bearing_eq (sub_ne_zero.mpr (sep H h1 x)), hval,
    bearing_eq (sub_ne_zero.mpr (sep A a1 x)), ← mul_div_assoc] at eq
  exact (div_eq_div_iff
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (sep H h1 x))))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (sep A a1 x))))).mp eq

end SquarePeg.AlignedIncidence
