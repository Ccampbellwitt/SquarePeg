import SquarePeg.PairedDepthsSheet
import SquarePeg.PairedDepthsMatched
import SquarePeg.ProtectedMidpoint

/-!
# Outer and inner angular data and genuine graph contacts

The angle is a real lift on a punctured closed quadrant. Its two
axis inequalities are the part of the winding calculation used here.
No global localization or winding assumption is inferred in this file.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Real Set AlignedIncidence Exchange
open scoped unitInterval

def chart (L : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc 0 L ∧ 0 < p.1 + p.2}

def changes (f g : ℝ → ℝ) (s t h : ℝ) : ℂ :=
  coords (leftChange f s t h) (rightChange g s t h)

def outerVector (f g : ℝ → ℝ) (s t : ℝ) : ℂ :=
  changes f g s t (f s + g t)

def innerVector (f g : ℝ → ℝ) (r x : ℝ) : ℂ :=
  changes f g (r+(f r+g x)) (x+(f r+g x)) (f r+g x)

structure CornerLift (v : ℝ → ℝ → ℂ) (L : ℝ) where
  angle : ℝ × ℝ → ℝ
  continuous : ContinuousOn angle (chart L)
  nonzero : ∀ p ∈ chart L, v p.1 p.2 ≠ 0
  lift : ∀ p ∈ chart L, Circle.exp (angle p) = bearing (v p.1 p.2)
  horizontal : ∀ s ∈ Ioc 0 L, southwest < angle (s,0)
  vertical : ∀ t ∈ Ioc 0 L, angle (0,t) < southwest

variable {f g : ℝ → ℝ} {s t h r x L : ℝ} {v : ℝ → ℝ → ℂ}

theorem CornerLift.high (w : CornerLift v L)
    (hs : s ∈ Ioc 0 L) (ht : t ∈ Icc 0 L)
    (edge : ∀ y ∈ Icc 0 t, 0 ≤ (v s y).re) :
    southwest < w.angle (s,t) := by
  haveI : PreconnectedSpace (Icc 0 t) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let p : Icc 0 t → ℝ × ℝ := fun y => (s,y)
  have cp : Continuous p := continuous_const.prodMk continuous_subtype_val
  have mem (y) : p y ∈ chart L :=
    ⟨⟨hs.1.le,hs.2⟩,⟨y.property.1,y.property.2.trans ht.2⟩,add_pos_of_pos_of_nonneg hs.1 y.property.1⟩
  have ca : Continuous (w.angle ∘ p) :=
    w.continuous.comp_continuous cp mem
  exact above_ray (fun y => w.nonzero _ (mem y)) ca (fun y => w.lift _ (mem y))
    (fun y => edge y y.property) (a := ⟨0,left_mem_Icc.mpr ht.1⟩) (w.horizontal _ hs)
    ⟨t,right_mem_Icc.mpr ht.1⟩

theorem CornerLift.low (w : CornerLift v L)
    (ht : t ∈ Ioc 0 L) (hs : s ∈ Icc 0 L)
    (edge : ∀ y ∈ Icc 0 s, 0 ≤ (v y t).im) :
    w.angle (s,t) < southwest := by
  haveI : PreconnectedSpace (Icc 0 s) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let p : Icc 0 s → ℝ × ℝ := fun y => (y,t)
  have cp : Continuous p := continuous_subtype_val.prodMk continuous_const
  have mem (y) : p y ∈ chart L :=
    ⟨⟨y.property.1,y.property.2.trans hs.2⟩,⟨ht.1.le,ht.2⟩,add_pos_of_nonneg_of_pos y.property.1 ht.1⟩
  have ca : Continuous (w.angle ∘ p) :=
    w.continuous.comp_continuous cp mem
  exact below_ray (fun y => w.nonzero _ (mem y)) ca (fun y => w.lift _ (mem y))
    (fun y => edge y y.property) (a := ⟨0,left_mem_Icc.mpr hs.1⟩) (w.vertical _ ht)
    ⟨s,right_mem_Icc.mpr hs.1⟩

theorem genuine_negative (hf : InCone f) (hg : InCone g)
    (pos : 0 < f s + g t)
    (a : leftChange f s t h ≤ 0) (b : rightChange g s t h ≤ 0) :
    h < min s t := by
  unfold leftChange at a
  unfold rightChange at b
  by_cases l : 0 < s-h
  · have e := (hf.2 _ l).2
    have z := nonnegative_height hf s
    exact lt_min (by linarith) (by linarith)
  rw [hf.1 _ (not_lt.mp l)] at a
  by_cases v : 0 < t-h
  · linarith [(hg.2 _ v).2, nonnegative_height hg t]
  rw [hg.1 _ (not_lt.mp v)] at b
  linarith

theorem chart_positive (hf : InCone f) (hg : InCone g)
    (c : (s,t) ∈ chart L) : 0 < f s + g t := by
  have e : 0 < s+t := c.2.2
  rcases lt_or_ge 0 s with p|n
  · exact add_pos_of_pos_of_nonneg (hf.2 _ p).1 (nonnegative_height hg t)
  exact add_pos_of_nonneg_of_pos (nonnegative_height hf s) (hg.2 _ (by linarith)).1

/-- Four genuine graph marks give the existing centered-square
predicate, in any translated and rotated (or rescaled) chart. -/
theorem graph_square {Γ : Set ℂ} {o d : ℂ} (nd : d ≠ 0)
    (upper : ∀ y ∈ Ioc 0 L, o+d*coords y (g y) ∈ Γ)
    (lower : ∀ y ∈ Ioc 0 L, o+d*coords y (-f y) ∈ Γ)
    (hs : s ≤ L) (ht : t ≤ L) (hp : 0 < h) (gen : h < min s t)
    (outer : f s+g t = h) (inner : f (s-h)+g (t-h) = h)
    (a : leftChange f s t h = 0) :
    HasCenteredSquare Γ := by
  obtain ⟨sh,th⟩ := lt_min_iff.mp gen
  let M := coords s (-f s)
  let Q := coords (t-h) (g (t-h))
  let B := coords t (g t)
  let C := coords (s-h) (-f (s-h))
  have nz : M-Q ≠ 0 := by
    intro zero
    have e := congrArg Complex.im (sub_eq_zero.mp zero)
    have i := congrArg Complex.re (sub_eq_zero.mp zero)
    simp only [M,Q,coords_im,coords_re] at e i
    unfold leftChange at a
    linarith
  have per : B-C = Complex.I*(M-Q) := by
    unfold leftChange at a
    apply Complex.ext <;>
      simp only [M,Q,B,C,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im,zero_mul,one_mul,coords_re,coords_im] <;> linarith
  have mid : B+C = M+Q := by
    unfold leftChange at a
    apply Complex.ext <;> simp only [M,Q,B,C,Complex.add_re,Complex.add_im,
      coords_re,coords_im] <;> linarith
  have nq : o+d*Q ∈ Γ := upper _ ⟨sub_pos.mpr th,by linarith⟩
  have nc : o+d*C ∈ Γ := lower _ ⟨sub_pos.mpr sh,by linarith⟩
  have nm : o+d*M ∈ Γ := lower _ ⟨hp.trans sh,hs⟩
  have nb : o+d*B ∈ Γ := upper _ ⟨hp.trans th,ht⟩
  apply square_of_centered_diagonals nq nc nm nb
  · rw [add_sub_add_left_eq_sub,← mul_sub]
    exact mul_ne_zero nd nz
  · rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,per,mul_left_comm]
  · linear_combination d * mid

/-- One equation can be dropped because the two residual sums agree. -/
theorem corner_zero (outer : f s+g t = h) (a : leftChange f s t h = 0)
    (b : rightChange g s t h = 0) : f (s-h)+g (t-h) = h := by
  unfold leftChange at a
  unfold rightChange at b
  linarith

end SquarePeg.ArcReturn.PairedDepths
end
