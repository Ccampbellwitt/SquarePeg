import SquarePeg.SignedMidpoint

/-! # Tests for the short arc of a widening trapezoid

The orthonormal frame has depth H. The outer and inner lengths
are (1-h)H and (1+h)H, respectively. Coordinates are relative to
the proposed tip. No order of the radii along the arms is used.
-/
noncomputable section
namespace SquarePeg.FoldedRays
open InvariantFour BalancedContinuum ChordSplit

theorem chord_sums (p : Four) (h : ℝ)
    (he : defect p = -(h:ℂ) * (firstDiag p + secondDiag p)) :
    2*(p.2.2-p.1.1) = (1-(h:ℂ))*(firstDiag p+secondDiag p) ∧
    2*(p.2.1-p.1.2) = (1+(h:ℂ))*(firstDiag p+secondDiag p) := by
  unfold defect firstDiag secondDiag at *
  constructor
  · linear_combination he
  · linear_combination -he

theorem sight (H h : ℝ) (hH : 0 < H) (hh : 0 ≤ h) :
    0 < H*H + h*H*H := by positivity

theorem ray_distance {x y a b u v Δ : ℝ}
    (e : x^2+y^2=1) (f : a^2+b^2=1) (sep : (x-a)^2+(y-b)^2=4*Δ^2)
    (d : Δ^2 ≤ 1) (u₀ : 0 ≤ u) (v₀ : 0 ≤ v) :
    (Δ*u)^2 ≤ (u*x-v*a)^2+(u*y-v*b)^2 := by
  have aux : (u*x-v*a)^2+(u*y-v*b)^2 =
      Δ^2*(u+v)^2+(1-Δ^2)*(u-v)^2 := by
    linear_combination (u^2-u*v)*e + (v^2-u*v)*f + u*v*sep
  rw [aux,mul_pow]
  have uv : u^2 ≤ (u+v)^2 := by gcongr; linarith
  exact (mul_le_mul_of_nonneg_left uv (sq_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr d) (sq_nonneg _)))

theorem depth_bound {H Δ R ε : ℝ}
    (hr : 0 < R) (hd : 0 < Δ) (d : Δ ≤ 1) (he : 4096*ε ≤ Δ^2)
    (dist : Δ*(2*R/5) ≤ 3*H/2 + 2*ε*R) : Δ*R/4 ≤ H := by
  have a : 4096*ε ≤ Δ := he.trans (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right a hr.le,mul_pos hd hr]

theorem det_budget {H Δ R ε : ℝ}
    (hr : 0 < R) (hd : 0 < Δ) (he : 4096*ε ≤ Δ^2)
    (size : Δ*R/4 ≤ H) : 2*ε*R^2 ≤ H^2/128 := by
  have h := pow_le_pow_left₀ (by positivity) size 2
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg R)]

theorem determinants (x y H h : ℝ) :
    x*(y-(1+h)*H/2) - (y-(1-h)*H/2)*(x-H) =
      H*(y-((1-h)*H/2+h*x)) ∧
    x*(y+(1+h)*H/2) - (y+(1-h)*H/2)*(x-H) =
      H*(y+((1-h)*H/2+h*x)) := by constructor <;> ring

theorem center_bounds {x y H h : ℝ} (hH : 0 < H) (lo : 0 ≤ h) (hi : h ≤ 1)
    (a : |H*(y-((1-h)*H/2+h*x))| ≤ H^2/128)
    (b : |H*(y+((1-h)*H/2+h*x))| ≤ H^2/128) :
    |y| ≤ H/128 ∧ x ≤ H/32 := by
  have cut (z : ℝ) (hz : |H*z| ≤ H^2/128) : |z| ≤ H/128 := by
    rw [abs_mul,abs_of_pos hH] at hz
    apply le_of_mul_le_mul_left _ hH
    linarith
  obtain ⟨a₁,a₂⟩ := abs_le.mp (cut _ a)
  obtain ⟨b₁,b₂⟩ := abs_le.mp (cut _ b)
  constructor
  · rw [abs_le]; constructor <;> linarith
  · by_contra! bad
    linarith [mul_le_mul_of_nonneg_left bad.le lo,
      mul_nonneg (sub_nonneg.mpr hi) hH.le]

theorem inward_gap {x y H h r R : ℝ} (hH : 0 < H) (lo : 0 ≤ h)
    (cy : |y| ≤ H/128) (cx : x ≤ H/32)
    (outer : r ≤ |x| + (|y| + (1-h)*H/2)) (inner : H-x ≤ R) :
    r + H/3 < R := by
  rcases le_total 0 x with he|he
  · rw [abs_of_nonneg he] at outer
    linarith [mul_nonneg lo hH.le]
  · rw [abs_of_nonpos he] at outer
    linarith [mul_nonneg lo hH.le]

theorem first_exit {H r R : ℝ} (hH : 0 < H)
    (gap : r + H/3 < R) (record : R ≤ r) : False := by linarith

theorem center_clearance {H Δ R ε r u : ℝ} (hr : 0 < R)
    (hd : 0 < Δ) (d : Δ ≤ 1) (he : 4096*ε ≤ Δ^2)
    (size : Δ*R/4 ≤ H)
    (nearest : r ≤ R/2 + 2*(Δ/32+ε)*R) (gap : u + H/3 < r) :
    u < R/2 := by
  have a : 4096*ε ≤ Δ := he.trans (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right a hr.le,mul_pos hd hr]

/-- The linear part of the one-graph inverse calculation. -/
theorem inverse_increment {a b u v x y : ℝ}
    (e₁ : v*(1+b)-a*u = -y) (e₂ : b*v+u-v = x) :
    (1-a+b+a*b)*v = a*x-y ∧
      (1-a+b+a*b)*(x+v) = (1+b+a*b)*x-y := by
  constructor <;> linear_combination e₁ + a*e₂

theorem cone_gain {m c x y : ℝ} (hm : 0 < m) (hm' : m < 1)
    (hc : m < c) (hc' : c*m < 1)
    (hn : x ≠ 0 ∨ y ≠ 0)
    (a : y ≤ m*|x|) (b : -x ≤ m*|y|) :
    0 < c*x-y := by
  rcases lt_trichotomy x 0 with u|u|u
  · rw [abs_of_neg u] at a
    have neg : y < 0 := by
      by_contra! h
      rw [abs_of_nonneg h] at b
      linarith [mul_lt_mul_of_pos_right hm' (neg_pos.mpr u),
        mul_le_mul_of_nonneg_right hm'.le h]
    rw [abs_of_neg neg] at b
    linarith [mul_le_mul_of_nonneg_left b (hm.le.trans hc.le),
      mul_lt_mul_of_pos_right hc' (neg_pos.mpr neg)]
  · simp [u] at a hn ⊢
    exact lt_of_le_of_ne a hn
  · rw [abs_of_pos u] at a
    linarith [mul_lt_mul_of_pos_right hc u]

open RelativePhase AlignedIncidence Set
open scoped unitInterval

/-- A complex motion with essential quotient of endpoint directions has a zero. -/
theorem motion_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (H : I × X → ℂ) (ch : Continuous H)
    (he : Essential (∅ : Set X)
      (fun x => bearing (H (0,x)) / bearing (H (1,x)))) :
    ∃ p, H p = 0 := by
  by_contra! hn
  let F := fun p => bearing (H p)
  have cf : Continuous F := continuous_bearing ch hn
  have e := essential_homotopy (G := fun _ => (1 : Circle)) he
    (fun p : I × X => F p / F (1,p.2))
    (cf.div' (cf.comp (continuous_const.prodMk continuous_snd)))
    0 1 (fun _ => rfl) (fun _ => div_self' _) (fun _ _ h => h.elim)
  exact e ⟨fun _ => 0,continuous_const,fun _ => Circle.exp_zero,fun _ h => h.elim⟩

/-- Fix a common real chord start. Every compatible continuous motion on
the same connected set of pairs then encounters zero. -/
theorem common_start {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    {F : X → Circle} (cf : Continuous F) (he : Essential ∅ F)
    {z : X → ℝ} (cz : Continuous z) :
    ∃ K : Set (X × X), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, z p.1 = z p.2) ∧
      ∀ H : I × K → ℂ, Continuous H →
        (∀ p : K, bearing (H (0,p)) / bearing (H (1,p)) =
          F p.val.1 / F p.val.2) → ∃ q, H q = 0 := by
  obtain ⟨K,hk,ck,ek,ne⟩ := relative_pairs cf he cz
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  refine ⟨K,hk,ck,ek,fun H ch ends => motion_zero H ch ?_⟩
  simp_rw [ends]
  exact ne

/-- The endpoint phases may also be deformed through nonzero fields. -/
theorem adjusted_motion {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → Circle} (he : Essential ∅ F)
    (H : I × X → ℂ) (ch : Continuous H)
    (P Q : I × X → ℂ) (cp : Continuous P) (cq : Continuous Q)
    (np : ∀ p, P p ≠ 0) (nq : ∀ p, Q p ≠ 0)
    (start : ∀ x, bearing (P (0,x)) / bearing (Q (0,x)) = F x)
    (last : ∀ x, P (1,x) = H (0,x) ∧ Q (1,x) = H (1,x)) :
    ∃ p, H p = 0 := by
  apply motion_zero H ch
  exact essential_homotopy he (fun p => bearing (P p) / bearing (Q p))
    ((continuous_bearing cp np).div' (continuous_bearing cq nq)) 0 1 start
    (fun x => by dsimp only; rw [(last x).1,(last x).2]) (fun _ _ h => h.elim)

theorem corrected_nonzero {d a b : ℝ} (hn : d ≠ 0 ∨ a ≠ 0)
    (hb : a = 0 → b = 1) (r : ℝ) :
    (↑(d+r*(b-1)) : ℂ) + ↑a * Complex.I ≠ 0 := by
  intro he
  have ha : a = 0 := by simpa using congrArg Complex.im he
  have hd : d = 0 := by simpa [hb ha] using congrArg Complex.re he
  exact hn.elim (· hd) (· ha)

/-- Recover both coordinates of the midpoint along the extended sector. -/
theorem sweep_projections {p : Four} {r t : ℝ}
    (he : defect p = -(r:ℂ)*((1-(t:ℂ))*firstDiag p+(t:ℂ)*secondDiag p))
    (perp : projection (firstDiag p) (secondDiag p) = 0)
    (eq : projection (secondDiag p) (secondDiag p) =
      projection (firstDiag p) (firstDiag p)) :
    projection (defect p) (firstDiag p) =
      -r*(1-t)*projection (firstDiag p) (firstDiag p) ∧
    projection (defect p) (secondDiag p) =
      -r*t*projection (firstDiag p) (firstDiag p) := by
  rw [he]
  simp only [projection,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.add_re,
    Complex.add_im] at *
  constructor
  · linear_combination -r*t*perp
  · linear_combination -r*(1-t)*perp - r*t*eq

theorem sweep_sight {r t n : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hn : 0 < n) :
    0 < (n - (-r*t*n))/2 := by
  have : 0 ≤ r*t*n := by positivity
  linarith

/-- Beyond t=1 the first reading is strictly positive. The other is
strictly negative, with sum controlled by the scale. -/
theorem past_axis {r t n : ℝ} (hr : 0 < r) (ht : 1 < t) (hn : 0 < n) :
    0 < -r*(1-t)*n ∧ -r*t*n < 0 ∧
    -r*(1-t)*n + -r*t*n = -r*n := by
  refine ⟨mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hr)
    (sub_neg.mpr ht)) hn, ?_, by ring⟩
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hr)
    (by linarith)) hn

theorem sector_collision {a b r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (ha : a = -r*(1-t)) (hb : b = -r*t)
    (collision : (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨
      (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = -1)) :
    a = -1 ∧ b = -1 := by
  have h : b ≤ 0 := hb.trans_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have e : a + b = -r := by rw [ha,hb]; ring
  rcases collision with ab|ab|ab|ab
  · linarith [ab.2]
  · linarith [ab.2]
  · linarith [ab.1,ab.2]
  · exact ab

end SquarePeg.FoldedRays
end
