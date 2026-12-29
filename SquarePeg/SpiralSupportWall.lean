import SquarePeg.MarkedHeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Two support projections and the decay test on an incoming spiral
The three-contact degree and the interval enclosures are external inputs. -/

noncomputable section
namespace SquarePeg.SpiralSupportWall
open Set Real

theorem upper_support {g k x y : ℝ} (s : g ≤ k) (a : 0 < y)
    (b : 1 < x - k*y) : 1 < x - g*y := by
  linarith [mul_le_mul_of_nonneg_right s a.le]

theorem lower_support {g k x y : ℝ} (s : k ≤ g) (a : y < 0)
    (b : 1 < x - k*y) : 1 < x - g*y := by
  linarith [mul_le_mul_of_nonpos_right s a.le]

theorem paired_support {g k x y p q : ℝ}
    (pos : 0 < y) (neg : q < 0) (h : 1 < x-k*y) (j : 1 < p-k*q) :
    1 < x-g*y ∨ 1 < p-g*q := by
  rcases le_total g k with w|w
  · exact Or.inl (upper_support w pos h)
  · exact Or.inr (lower_support w neg j)

theorem lower_side {A B : ℂ} (bound : ‖A‖ ≤ (63/100)*‖B‖) :
    (37/100)*‖B‖ ≤ ‖B-A‖ := by
  linarith [norm_sub_norm_le B A]

theorem radial_faces {r : ℝ} (lo : 39/100 ≤ r) (hi : r ≤ 63/100) :
    (70/100 : ℝ)^2 < r^2+(1-r)^2 ∧ r^2+(1-r)^2 < (80/100 : ℝ)^2 ∧
    (110/100 : ℝ)^2 < 1+2*r^2 ∧ (1-Real.sqrt 2*r)^2 < (45/100 : ℝ)^2 := by
  have pos := Real.sqrt_nonneg 2
  have b : Real.sqrt 2 < 15/10 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have c : 1411/1000 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have d : 0 ≤ 1-Real.sqrt 2*r := by nlinarith
  have e : 1-Real.sqrt 2*r < 45/100 := by nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [sq_nonneg (r-1/2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · nlinarith
  · nlinarith

theorem partner_square {G : Set ℂ} {A B C Q : ℂ}
    (a : A ∈ G) (b : B ∈ G) (c : C ∈ G) (q : Q ∈ G)
    (nz : C-B ≠ 0) (h : C-A = Complex.I*(B-A) ∨ C-A = -Complex.I*(B-A))
    (f : Q = B+(C-A)) : Exchange.HasCenteredSquare G := by
  rcases h with h|h
  · apply MarkedHeight.height_square (u := 1) a b c q nz h _ rfl
    simpa using f
  · apply MarkedHeight.height_square (u := 1) a c b q (sub_ne_zero.mpr
      (Ne.symm (sub_ne_zero.mp nz))) _ _ rfl
    · rw [h, ← mul_assoc]
      simp
    · rw [Complex.ofReal_one, one_mul]
      linear_combination f

theorem transport_hit {K : Type*} [MetricSpace K] [CompactSpace K]
    {I J : Set K} {h : K → ℝ} (ci : IsClosed I) (cj : IsClosed J)
    (ch : Continuous h) (start : ∀ z ∈ I, 0 < h z) (finish : ∀ z ∈ J, h z < 0)
    (q : Set K → ℤ) (net : ℤ) (nz : net ≠ 0)
    (count : ∀ V, IsClopen V → I ⊆ V → Disjoint V J → q V = net)
    (balance : ∀ V, IsClopen V → q V = 0) :
    ∃ S : Set K, IsCompact S ∧ IsConnected S ∧ (I ∩ S).Nonempty ∧
      (J ∩ S).Nonempty ∧ ∃ z ∈ S, h z = 0 := by
  obtain ⟨S,k,t,⟨x,p,r⟩,⟨y,l,v⟩⟩ :=
    SpiralCancellation.transport ci cj q net nz count balance
  exact ⟨S,k,t,⟨x,p,r⟩,⟨y,l,v⟩, t.isPreconnected.intermediate_value v r
    ch.continuousOn ⟨(finish y l).le,(start x p).le⟩⟩

def projection (m x : ℝ) : ℝ := Real.exp (-m*x) * (Real.cos x+m*Real.sin x)

theorem projection_deriv (m x : ℝ) :
    HasDerivAt (projection m) (-(1+m^2)*Real.exp (-m*x)*Real.sin x) x := by
  have a := ((hasDerivAt_id' x).const_mul (-m)).exp
  have b := (Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul m)
  convert a.mul b using 1
  ring

theorem projection_le {m x : ℝ} (lo : -π ≤ x) (hi : x ≤ π) :
    projection m x ≤ 1 := by
  let f := fun t => -(1+m^2)*Real.exp (-m*t)*Real.sin t
  have hh : Continuous (projection m) :=
    continuous_iff_continuousAt.mpr fun t => (projection_deriv m t).continuousAt
  have h0 : projection m 0 = 1 := by simp [projection]
  have hx : ∀ t, -(1+m^2)*Real.exp (-m*t) ≤ 0 := by
    intro t
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le
  rw [← h0]
  rcases le_total x 0 with e|e
  · have up : MonotoneOn (projection m) (Icc (-π) 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f) (convex_Icc _ _) hh.continuousOn
        (fun t _ => (projection_deriv m t).hasDerivWithinAt)
      intro t ht
      have h := interior_subset ht
      exact mul_nonneg_of_nonpos_of_nonpos (hx t) (Real.sin_nonpos_of_nonnpos_of_neg_pi_le h.2 h.1)
    exact up ⟨lo,e⟩ ⟨by linarith [Real.pi_pos],le_rfl⟩ e
  · have down : AntitoneOn (projection m) (Icc 0 π) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f) (convex_Icc _ _) hh.continuousOn
        (fun t _ => (projection_deriv m t).hasDerivWithinAt)
      intro t ht
      have h := interior_subset ht
      exact mul_nonpos_of_nonpos_of_nonneg (hx t) (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
    exact down ⟨le_rfl,Real.pi_pos.le⟩ ⟨e,hi⟩ e

theorem tilted_bound {m x t r : ℝ} (lo : -π ≤ x-t) (hi : x-t ≤ π)
    (pos : 0 ≤ r) (up : r ≤ Real.exp (-m*x)) :
    r*(Real.cos (x-t)+m*Real.sin (x-t)) ≤ Real.exp (-m*t) := by
  by_cases h : 0 ≤ Real.cos (x-t)+m*Real.sin (x-t)
  · apply (mul_le_mul_of_nonneg_right up h).trans
    have e := mul_le_mul_of_nonneg_left (projection_le (m := m) lo hi)
      (Real.exp_pos (-m*t)).le
    unfold projection at e
    rw [← mul_assoc, ← Real.exp_add, show -m*t + -m*(x-t) = -m*x by ring, mul_one] at e
    exact e
  · exact (mul_nonpos_of_nonneg_of_nonpos pos (le_of_not_ge h)).trans (Real.exp_pos _).le

theorem linear_identity {x y u v : ℝ} (m : ℝ) (h : u = x+y) (k : v = 1+y-x) :
    (v-m*u) + ((1+m)*x+(m-1)*y) = 1 := by
  rw [h,k]
  ring

theorem decay_obstruction {m a c r s : ℝ}
    (a₀ : -π ≤ a-7*π/4) (a₁ : a-7*π/4 ≤ π)
    (c₀ : -π ≤ c-π/2) (c₁ : c-π/2 ≤ π)
    (ra : 0 ≤ r) (sc : 0 ≤ s)
    (ar : r ≤ Real.exp (-m*a)) (cr : s ≤ Real.exp (-m*c))
    (drop : Real.exp (-m*(π/2)) + Real.sqrt 2*Real.exp (-m*(7*π/4)) < 1)
    (needed : 1 = s*(Real.cos (c-π/2)+m*Real.sin (c-π/2)) +
      Real.sqrt 2*(r*(Real.cos (a-7*π/4)+m*Real.sin (a-7*π/4)))) : False := by
  have L := tilted_bound c₀ c₁ sc cr
  have R := mul_le_mul_of_nonneg_left (tilted_bound a₀ a₁ ra ar) (Real.sqrt_nonneg 2)
  linarith

theorem aligned_loss {r s : ℝ} (p : 0 ≤ r) (h : s^2 = 2*r^2-1)
    (ord : r ≤ s) (inside : s ≤ 1) : s = 1 := by
  nlinarith

theorem tail_bound {m x u v w z b : ℝ}
    (mx : u+m*x ≤ b) (tail : z ≤ v)
    (fall : v+m*(9*π/4) ≤ u) (mp : 0 ≤ m)
    (window : w ≤ 9*π/4) (base : u ≤ b) :
    z+m*w ≤ b ∧ z+m*w ≤ b-m*x := by
  constructor <;> linarith [mul_le_mul_of_nonneg_left window mp]

theorem noise_secant {x y r s L : ℝ} (length : 17/100 ≤ y-x)
    (mean_lo : (9/100)*(y-x) ≤ L) (mean_hi : L ≤ (111/1000)*(y-x))
    (error : |(r-s)-L| ≤ 14/10000) :
    2/25*(y-x) ≤ r-s ∧ r-s ≤ 1/8*(y-x) := by
  rw [abs_le] at error
  constructor <;> linarith

theorem opposite_radii {A B C Q : ℂ}
    (h : C-A = Complex.I*(B-A)) (k : Q = B+(C-A)) :
    ‖Q‖^2+‖A‖^2 = ‖B‖^2+‖C‖^2 := by
  rw [k,h,show C = Complex.I*(B-A)+A from sub_eq_iff_eq_add.mp h]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem farthest_rise {A B C Q : ℂ}
    (h : C-A = Complex.I*(B-A)) (k : Q = B+(C-A))
    (hi : ‖Q‖ < ‖B‖) : ‖C‖ < ‖A‖ := by
  have e := opposite_radii h k
  by_contra! le
  nlinarith [norm_nonneg Q, norm_nonneg A]

theorem rise_sector {r s x y : ℝ} (rise : s < r)
    (nn : 0 ≤ s) (size : x^2+y^2 = r^2)
    (c : s^2 = 1+2*r^2+2*(y-x)) :
    0 < x ∧ y < 0 := by
  have j : x^2+y^2 < 2*(x-y)-1 := by nlinarith
  constructor
  · by_contra! d
    linarith [sq_nonneg (y+1), sq_nonneg x]
  · by_contra! d
    linarith [sq_nonneg (x-1), sq_nonneg y]

theorem rise_angle {r s a c : ℝ}
    (rise : s < r) (nn : 0 ≤ s)
    (norm : s^2 = 1+2*r^2+2*(r*Real.sin a-r*Real.cos a))
    (amin : 5*π/4 ≤ a) (amax : a ≤ 11*π/4) (cmax : c ≤ π) :
    π/2 < a-c ∧ a < 2*π := by
  obtain ⟨u,v⟩ := rise_sector (x:=r*Real.cos a) (y:=r*Real.sin a) rise nn
    (by nlinarith [congrArg (fun t : ℝ => r^2*t) (Real.sin_sq_add_cos_sq a)]) norm
  have rp : 0 < r := by linarith
  have low : 3*π/2 < a := by
    by_contra! lo
    have j := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ 3*π/2-a by linarith) (show 3*π/2-a ≤ π by linarith [Real.pi_pos])
    rw [show 3*π/2-a = π+(π/2-a) by ring, Real.sin_add, Real.sin_pi,
      Real.cos_pi, Real.sin_pi_div_two_sub] at j
    nlinarith
  have high : a < 2*π := by
    by_contra! hi
    have j := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ a-2*π by linarith) (show a-2*π ≤ π by linarith [Real.pi_pos])
    rw [Real.sin_sub_two_pi] at j
    nlinarith
  exact ⟨by linarith,high⟩

theorem aligned_unit {r s : ℝ} (rn : 0 ≤ r) (sn : 0 ≤ s)
    (cap : r ≤ 1) (h : s^2 = 2*r^2-1)
    (ordered : ¬s < r) : r = 1 ∧ s = 1 := by
  have e := le_of_not_gt ordered
  have l : s ≤ 1 := by nlinarith
  have o := aligned_loss rn h e l
  exact ⟨by nlinarith,o⟩

theorem quarter_squeeze {r₀ r₁ r₂ r₃ : ℝ}
    (ab : r₁ ≤ r₀) (bc : r₂ ≤ r₁) (cd : r₃ ≤ r₂)
    (close : r₀ ≤ r₃) : r₁ = r₀ ∧ r₂ = r₀ ∧ r₃ = r₀ := by
  exact ⟨by linarith,by linarith,by linarith⟩

end SquarePeg.SpiralSupportWall
