import SquarePeg.RootProjection

/-!
# A connected sweep of open spokes

Strict determinant signs at two fixed points suffice for a simultaneous
sweep over a compact connected parameter space. The scalar crossing
step uses the relative phase localization in RootProjection.
-/

noncomputable section

namespace SquarePeg.Spokes

open Set

/-- The target point of a spoke from P, with weight r at C. -/
def target (C B : ℂ) (r : ℝ) : ℂ := r • C + (1-r) • B

/-- Signed determinant of the target and test vectors based at P. -/
def test (P C B Y : ℂ) (r : ℝ) : ℝ :=
  (target C B r - P).re * (Y-P).im - (target C B r - P).im * (Y-P).re

private theorem inside {P C B Y : ℂ} {r : ℝ}
    (py : Y.re ≤ P.re) (yt : (target C B r).re < Y.re)
    (ne : Y ≠ P) (zero : test P C B Y r = 0) :
    ∃ s ∈ Ioo (0:ℝ) 1, Y = P + s • (target C B r - P) := by
  let D := target C B r
  have lt : 0 < P.re - D.re := sub_pos.mpr (yt.trans_le py)
  have det : (D.re - P.re) * (Y.im - P.im) - (D.im - P.im) * (Y.re - P.re) = 0 := by
    simpa only [test,D,Complex.sub_re,Complex.sub_im] using zero
  let s := (P.re - Y.re) / (P.re - D.re)
  have eq : Y = P + s • (D - P) := by
    apply Complex.ext
    · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,Complex.sub_re,s]
      field_simp
      ring
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.sub_im,s]
      field_simp
      linarith
  have nz : s ≠ 0 := fun h => ne (by simpa [h] using eq)
  exact ⟨s,⟨lt_of_le_of_ne (div_nonneg (sub_nonneg.mpr py) lt.le) nz.symm,
    (div_lt_one lt).mpr (sub_lt_sub_left yt _)⟩,eq⟩

variable {X T : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [MetricSpace T] [CompactSpace T] [ConnectedSpace T]
    {P C B : X → ℂ} {Y : T × X → ℂ} {β : T × X → ℝ}

/-- Joint determinant crossing, allowing both the test point and the target
weight to depend on the entire pair. Only the relative depths are needed. -/
theorem joint (hp : Continuous P) (hc : Continuous C) (hb : Continuous B)
    (hy : Continuous Y) (hw : Continuous β)
    (py : ∀ z, (Y z).re ≤ (P z.2).re)
    (yt : ∀ z, (target (C z.2) (B z.2) (β z)).re < (Y z).re)
    (ne : ∀ z, Y z ≠ P z.2) {a b : X}
    (lo : ∀ t, test (P a) (C a) (B a) (Y (t,a)) (β (t,a)) < 0)
    (hi : ∀ t, 0 < test (P b) (C b) (B b) (Y (t,b)) (β (t,b))) :
    ∃ K : Set (T × X), IsCompact K ∧ IsConnected K ∧
      (∀ z ∈ K, ∃ s ∈ Ioo (0:ℝ) 1,
        Y z = P z.2 + s • (target (C z.2) (B z.2) (β z) - P z.2)) ∧
      ∀ t : T, ∃ x : X, (t,x) ∈ K := by
  let F := fun z : T × X => test (P z.2) (C z.2) (B z.2) (Y z) (β z)
  have cf : Continuous F := by unfold F test target; fun_prop
  obtain ⟨K,ck,ik,zeros,full⟩ := Exchange.continuum_projection F cf a b lo hi
  exact ⟨K,ck,ik,fun z h => inside (py z) (yt z) (ne z) (zeros z h),full⟩

private theorem target_left {C B : ℂ} {r : ℝ} (c : C.re < 0) (b : B.re ≤ 0)
    (hr : r ∈ Ioc (0:ℝ) 1) : (target C B r).re < 0 := by
  simp only [target,Complex.add_re,Complex.smul_re,smul_eq_mul]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hr.1 c)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2) b)

/-- At the support point zero, both determinant signs follow directly
from opposite tangent contacts. All strictly positive weights up to one
are allowed, even if B lies on the supporting line. -/
theorem at_support (hp : Continuous P) (hc : Continuous C) (hb : Continuous B)
    (hw : Continuous β)
    (pr : ∀ x, 0 ≤ (P x).re) (pn : ∀ x, P x ≠ 0)
    (cr : ∀ x, (C x).re < 0) (br : ∀ x, (B x).re ≤ 0)
    (rangeβ : ∀ z, β z ∈ Ioc (0:ℝ) 1) {a b : X}
    (ar : (P a).re = 0) (ai : (P a).im < 0)
    (zr : (P b).re = 0) (zi : 0 < (P b).im) :
    ∃ K : Set (T × X), IsCompact K ∧ IsConnected K ∧
      (∀ z ∈ K, ∃ s ∈ Ioo (0:ℝ) 1,
        0 = P z.2 + s • (target (C z.2) (B z.2) (β z) - P z.2)) ∧
      ∀ t : T, ∃ x : X, (t,x) ∈ K := by
  apply joint (Y := fun _ => 0) hp hc hb continuous_const hw
    (fun z => pr z.2) (fun z => target_left (cr _) (br _) (rangeβ z))
    (fun z => (pn z.2).symm) (a := a) (b := b)
  · intro t
    simp only [test,Complex.sub_re,Complex.sub_im,ar,Complex.zero_re,Complex.zero_im,
      sub_zero,zero_sub,mul_zero,Complex.neg_re,Complex.neg_im,neg_zero]
    exact mul_neg_of_neg_of_pos (target_left (cr a) (br a) (rangeβ (t,a))) (neg_pos.mpr ai)
  · intro t
    simp only [test,Complex.sub_re,Complex.sub_im,zr,Complex.zero_re,Complex.zero_im,
      sub_zero,zero_sub,mul_zero,Complex.neg_re,Complex.neg_im,neg_zero]
    exact mul_pos_of_neg_of_neg (target_left (cr b) (br b) (rangeβ (t,b))) (neg_neg_of_pos zi)

/-- One open neighborhood of the support point works for all continuous
choices of nearby marks in the left half-plane and all weights in the
fixed compact positive interval. -/
theorem near_support (T : Type*) [MetricSpace T] [CompactSpace T] [ConnectedSpace T]
    (hp : Continuous P) (hc : Continuous C) (hb : Continuous B)
    (pr : ∀ x, 0 ≤ (P x).re) (pn : ∀ x, P x ≠ 0)
    (cr : ∀ x, (C x).re < 0) (br : ∀ x, (B x).re ≤ 0)
    {a b : X} (ar : (P a).re = 0) (ai : (P a).im < 0)
    (zr : (P b).re = 0) (zi : 0 < (P b).im)
    {r0 : ℝ} (hr : r0 ∈ Ioc (0:ℝ) 1) :
    ∃ U : Set ℂ, IsOpen U ∧ 0 ∈ U ∧
      ∀ (Y : T × X → ℂ) (β : T × X → ℝ), Continuous Y → Continuous β →
      (∀ z, Y z ∈ U) → (∀ z, (Y z).re ≤ 0) → (∀ z, β z ∈ Icc r0 1) →
      ∃ K : Set (T × X), IsCompact K ∧ IsConnected K ∧
        (∀ z ∈ K, ∃ s ∈ Ioo (0:ℝ) 1,
          Y z = P z.2 + s • (target (C z.2) (B z.2) (β z) - P z.2)) ∧
        ∀ t : T, ∃ x : X, (t,x) ∈ K := by
  let W := {z : ℂ × X × ℝ |
    z.1 ≠ P z.2.1 ∧
    (target (C z.2.1) (B z.2.1) z.2.2).re < z.1.re ∧
    test (P a) (C a) (B a) z.1 z.2.2 < 0 ∧
    0 < test (P b) (C b) (B b) z.1 z.2.2}
  have op : IsOpen W := by
    simp only [W,setOf_and]
    refine IsOpen.inter (isClosed_eq continuous_fst
      (hp.comp (continuous_fst.comp continuous_snd))).isOpen_compl ?_
    refine IsOpen.inter (isOpen_lt ?_ ?_) (IsOpen.inter (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_))
    all_goals first | fun_prop | (simp only [test,target]; fun_prop)
  have sub : ({0} : Set ℂ) ×ˢ (univ ×ˢ Icc r0 1) ⊆ W := by
    rintro ⟨y,x,r⟩ ⟨hy,_,hr'⟩
    change y = 0 at hy
    subst y
    have pos : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1.trans_le hr'.1,hr'.2⟩
    refine ⟨(pn x).symm,target_left (cr x) (br x) pos,?_,?_⟩
    · change test (P a) (C a) (B a) 0 r < 0
      simp only [test,Complex.sub_re,Complex.sub_im,ar,Complex.zero_re,Complex.zero_im,
        sub_zero,zero_sub,mul_zero,Complex.neg_re,Complex.neg_im,neg_zero]
      exact mul_neg_of_neg_of_pos (target_left (cr a) (br a) pos) (neg_pos.mpr ai)
    · change 0 < test (P b) (C b) (B b) 0 r
      simp only [test,Complex.sub_re,Complex.sub_im,zr,Complex.zero_re,Complex.zero_im,
        sub_zero,zero_sub,mul_zero,Complex.neg_re,Complex.neg_im,neg_zero]
      exact mul_pos_of_neg_of_neg (target_left (cr b) (br b) pos) (neg_neg_of_pos zi)
  obtain ⟨U,V,ou,_,u0,vs,box⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_univ.prod isCompact_Icc) op sub
  refine ⟨U,ou,u0 (mem_singleton _),?_⟩
  intro Y β hy hw ys yr rs
  have good (z) : (Y z,z.2,β z) ∈ W :=
    box (show (Y z,z.2,β z) ∈ U ×ˢ V from ⟨ys z,vs ⟨mem_univ _,rs z⟩⟩)
  exact joint hp hc hb hy hw (fun z => (yr z).trans (pr z.2))
    (fun z => (good z).2.1) (fun z => (good z).1) (a := a) (b := b)
    (fun t => (good (t,a)).2.2.1) (fun t => (good (t,b)).2.2.2)

end SquarePeg.Spokes
