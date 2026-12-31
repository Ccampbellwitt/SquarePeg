import SquarePeg.CollapseJunction
import SquarePeg.ArcSeparation

/-! # Closing the spiral

The winding calculation is external. The boundary count is the input to a
compact connected continuation argument.
-/

noncomputable section
namespace SquarePeg.SpiralClosure
open Set

def tip (X Y : ℂ) (t : ℝ) : ℂ :=
  (X + Y + Complex.I * (t : ℂ) * (Y - X)) / 2

theorem turn (X Y : ℂ) (t : ℝ) : tip Y X t = tip X Y (-t) := by
  unfold tip
  push_cast
  ring

theorem midpoint (X Y : ℂ) (t : ℝ) : tip X Y t + tip Y X t = Y + X := by
  unfold tip
  ring

theorem diagonal (X Y : ℂ) (t : ℝ) :
    tip X Y t - tip Y X t = Complex.I * (t : ℂ) * (Y-X) := by
  unfold tip
  ring

theorem ratio (X Y : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖tip X Y t - tip Y X t‖ = t * ‖Y-X‖ := by
  rw [diagonal, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht]

theorem perpendicular (X Y : ℂ) (t : ℝ) :
    (Y-X).re * (tip X Y t - tip Y X t).re +
    (Y-X).im * (tip X Y t - tip Y X t).im = 0 := by
  rw [diagonal]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem leg (X Y : ℂ) (t : ℝ) :
    4 * ‖tip X Y t - X‖^2 = (1+t^2)*‖Y-X‖^2 := by
  have e : (2:ℂ) * (tip X Y t - X) = (1+Complex.I*(t:ℂ))*(Y-X) := by
    unfold tip
    ring
  have h := congrArg (fun z : ℂ => ‖z‖^2) e
  simp only [norm_mul, mul_pow] at h
  have i : ‖(1:ℂ)+Complex.I*(t:ℂ)‖^2 = 1+t^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  rw [i] at h
  norm_num at h
  exact h

theorem other_leg (X Y : ℂ) (t : ℝ) :
    4 * ‖tip X Y t - Y‖^2 = (1+t^2)*‖Y-X‖^2 := by
  simpa only [turn X Y, neg_neg, neg_sq, norm_sub_rev X Y] using leg Y X (-t)

theorem leg_floor {X Y : ℂ} {d : ℝ} (t : ℝ) (h : d ≤ ‖Y-X‖) :
    d/2 ≤ ‖tip X Y t - X‖ := by
  have l := leg X Y t
  have p := norm_nonneg (tip X Y t - X)
  have u : ‖Y-X‖ ≤ 2 * ‖tip X Y t - X‖ := by
    nlinarith [sq_nonneg (t*‖Y-X‖), norm_nonneg (Y-X)]
  linarith

theorem six_bounds {X Y : ℂ} {d t : ℝ} (hd : 0 < d) (h : d ≤ ‖Y-X‖)
    (ht : 1/2 ≤ t) :
    d/2 ≤ ‖Y-X‖ ∧ d/2 ≤ ‖tip X Y t - tip Y X t‖ ∧
    d/2 ≤ ‖tip X Y t - X‖ ∧ d/2 ≤ ‖tip X Y t - Y‖ ∧
    d/2 ≤ ‖tip Y X t - X‖ ∧ d/2 ≤ ‖tip Y X t - Y‖ := by
  have k : d ≤ ‖X-Y‖ := by rwa [norm_sub_rev X Y]
  refine ⟨by linarith, ?_, leg_floor t h, ?_, ?_, leg_floor t k⟩
  · rw [ratio X Y (by linarith : 0 ≤ t)]
    nlinarith
  · simpa only [turn X Y, neg_neg] using leg_floor (-t) k
  · simpa only [turn Y X, neg_neg] using leg_floor (-t) h

theorem square {X Y : ℂ} {G : Set ℂ} (hx : X ∈ G) (hy : Y ∈ G)
    (ha : tip X Y 1 ∈ G) (hq : tip Y X 1 ∈ G) (nz : Y-X ≠ 0) :
    Exchange.HasCenteredSquare G := by
  apply Exchange.square_of_centered_diagonals hx hq hy ha nz _ (midpoint X Y 1)
  simpa using diagonal X Y 1

/-- A conserved integer count on clopen pieces of a compact solution space. -/
structure SliceCount {K : Type*} [MetricSpace K] (r : K → ℝ) (a b : ℝ) where
  lower : Set K → ℤ
  upper : Set K → ℤ
  full : ∀ U, IsClopen U → {x | r x = a} ⊆ U → lower U = lower univ
  empty : ∀ U, IsClopen U → Disjoint U {x | r x = b} → upper U = 0
  conservation : ∀ U, IsClopen U → lower U = upper U

variable {K : Type*} [MetricSpace K] [CompactSpace K] {r : K → ℝ} {a b : ℝ}

theorem spans (cr : Continuous r) (D : SliceCount r a b) (nz : D.lower univ ≠ 0) :
    ∃ S : Set K, IsCompact S ∧ IsConnected S ∧ a ∈ r '' S ∧ b ∈ r '' S := by
  have cl : IsClosed {x | r x = a} := isClosed_eq cr continuous_const
  have cu : IsClosed {x | r x = b} := isClosed_eq cr continuous_const
  by_contra no
  obtain ⟨U,o,h,m⟩ := (OuterArc.clopen_separation_iff cl cu).mpr (by
    intro x hx
    refine disjoint_left.mpr ?_
    intro y hy hb
    exact no ⟨connectedComponent x,isClosed_connectedComponent.isCompact,
      isConnected_connectedComponent,⟨x,mem_connectedComponent,hx⟩,y,hy,hb⟩)
  exact nz ((D.full U o h).symm.trans ((D.conservation U o).trans (D.empty U o m)))

theorem band (cr : Continuous r) (D : SliceCount r a b) (nz : D.lower univ ≠ 0) :
    ∃ S : Set K, IsCompact S ∧ IsConnected S ∧ Icc a b ⊆ r '' S := by
  obtain ⟨S,c,u,⟨x,hx,ex⟩,y,hy,ey⟩ := spans cr D nz
  refine ⟨S,c,u,?_⟩
  rw [← ex,← ey]
  exact u.isPreconnected.intermediate_value hx hy cr.continuousOn

theorem counted_square (cr : Continuous r) (D : SliceCount r a b) (nz : D.lower univ ≠ 0)
    (ha : a < 1) (hb : 1 < b) {X Y : K → ℂ} {G : Set ℂ}
    (marks : ∀ k, X k ∈ G ∧ Y k ∈ G ∧ tip (X k) (Y k) (r k) ∈ G ∧
      tip (Y k) (X k) (r k) ∈ G)
    (sep : ∀ k, Y k - X k ≠ 0) :
    ∃ S : Set K, IsCompact S ∧ IsConnected S ∧ Icc a b ⊆ r '' S ∧
      Exchange.HasCenteredSquare G := by
  obtain ⟨S,c,u,f⟩ := band cr D nz
  obtain ⟨k,_,e⟩ := f (show (1:ℝ) ∈ Icc a b from ⟨ha.le,hb.le⟩)
  obtain ⟨x,y,p,q⟩ := marks k
  rw [e] at p q
  exact ⟨S,c,u,f,square x y p q (sep k)⟩

/-- The two counts read at opposite diagonal orientations. -/
theorem force_compensation {left right localCount rest : ℤ}
    (decomp : left - right = localCount + rest) (matchEnds : left = right) :
    rest = -localCount := by omega

theorem sign_sectors {minus plus : ℕ} (someTip : 0 < minus + plus)
    {x y : ℤ} (neg : x = (minus:ℤ)) (pos : y = -(plus:ℤ)) :
    x ≠ 0 ∨ y ≠ 0 := by omega

theorem mixture {m p sym rev : ℕ} (someTip : 0 < m + p + sym + rev)
    {x y : ℤ} (hx : x = m + (sym:ℤ) + rev)
    (hy : y = -(p:ℤ) - sym - rev) :
    0 < x-y ∧ (x ≠ 0 ∨ y ≠ 0) := by omega

/-- The two local diameter ratios at the outer contact cannot both be small. -/
theorem outside_turning {k u : ℝ} (hu : 0 < u)
    (a : 1+u ≤ k*u) (b : 1+u ≤ k) : 2 ≤ k := by
  by_contra! h
  nlinarith

theorem bisector_dist {d s v : ℝ} (hs : 7/5 < s) (hv : 0 < v)
    (hd : 0 ≤ d) (e : d^2 = 1+v^2+s*v) :
    1+7/10*v < d ∧ v+7/10 < d := by
  have h := mul_lt_mul_of_pos_right hs hv
  constructor <;> nlinarith [sq_nonneg v]

theorem inside_turning {k s t u p q : ℝ} (hs : 7/5 < s) (hs' : s < 10/7)
    (ht : 0 < t) (hu : t < u) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ep : p^2 = 1+t^2+s*t) (eq : q^2 = 1+u^2+s*u)
    (a : p ≤ k*t) (b : q ≤ k*(u-t)) (c : q ≤ s*k) : 2 < k := by
  by_contra! h
  have h₁ := (bisector_dist hs ht hp ep).1
  have h₂ := (bisector_dist hs (ht.trans hu) hq eq).2
  have h₃ : p ≤ 2*t := a.trans (mul_le_mul_of_nonneg_right h ht.le)
  have h₄ : q ≤ 2*(u-t) := b.trans (mul_le_mul_of_nonneg_right h (by linarith))
  have h₅ : q ≤ s*2 := c.trans (mul_le_mul_of_nonneg_left h (by linarith))
  linarith

theorem root_two : 7/5 < Real.sqrt 2 ∧ Real.sqrt 2 < 10/7 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem stop_radius {r q c : ℝ} (hr : 0 < r)
    (big : 5/4 < q) (ratio' : 3*c/2 < q)
    (halt : r = 6/5 ∨ r*c = 1) : 3/2 < r*q := by
  rcases halt with h|h
  · rw [h]; linarith
  · nlinarith [mul_lt_mul_of_pos_left ratio' hr]

theorem ray_floor {r q d l : ℝ} (hr : 0 < r) (hit : d ≤ r*q) (hq : q < 2)
    (hl : 2/5 < l) : d/5 < r*l := by nlinarith

theorem branch_floor {r q d l : ℝ} (hr : 0 < r) (hit : d ≤ r*q) (hq : q < 3)
    (hl : 1 < l) : d/5 < r*l := by nlinarith

theorem completion {A B C Q : ℂ} {G : Set ℂ} (a : A ∈ G) (b : B ∈ G)
    (c : C ∈ G) (q : Q ∈ G) (nz : B-A ≠ 0)
    (rot : C=A+Complex.I*(B-A)) (last : Q=B+Complex.I*(B-A)) :
    Exchange.HasCenteredSquare G := by
  have h : C-B = Complex.I*(Q-A) := by
    rw [rot,last]
    linear_combination -(B-A)*Complex.I_sq
  have e : C+B=Q+A := by rw [rot,last]; ring
  have p : Q-A ≠ 0 := by
    intro z
    rw [z,mul_zero] at h
    apply nz
    linear_combination (1/2 : ℂ)*e - (1/2 : ℂ)*h + (1/2 : ℂ)*z
  exact Exchange.square_of_centered_diagonals a b q c p h e

end SquarePeg.SpiralClosure
