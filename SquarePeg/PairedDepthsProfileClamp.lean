import SquarePeg.MirrorVector
import SquarePeg.PairedDepthsLift
import SquarePeg.PairedDepthsRise
import SquarePeg.ExchangeIntersection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Swapping the arms and extending local profile tests by constant tails -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Real AlignedIncidence Exchange
open scoped ComplexConjugate

variable {f g : ℝ → ℝ} {L S : ℝ}

private theorem swap_chart {p : ℝ × ℝ} (hp : p ∈ chart L) : p.swap ∈ chart L :=
  ⟨hp.2.1,hp.1,add_comm p.1 p.2 ▸ hp.2.2⟩

private theorem swap_vector (s t : ℝ) :
    outerVector g f s t = Complex.I * conj (outerVector f g t s) := by
  apply Complex.ext <;>
    simp [outerVector, changes, coords_re, coords_im, leftChange, rightChange,
      add_comm (g s) (f t)] <;> ring

private theorem southwest_double : Circle.exp (2 * southwest) = bearing Complex.I := by
  rw [show 2 * southwest = 2 * π + π / 2 by unfold southwest; ring,
    Circle.exp_add, Circle.exp_two_pi, one_mul]
  simp [bearing, Complex.arg_I]

/-- Reflect the angle in the southwest ray when interchanging the arms. -/
def CornerLift.swapOuter (w : CornerLift (outerVector f g) L) :
    CornerLift (outerVector g f) L where
  angle p := 2 * southwest - w.angle p.swap
  continuous := continuousOn_const.sub
    (w.continuous.comp continuous_swap.continuousOn (fun _ hp => swap_chart hp))
  nonzero p hp := by
    rw [swap_vector]
    exact mul_ne_zero Complex.I_ne_zero (by simpa using w.nonzero _ (swap_chart hp))
  lift p hp := by
    have h := w.lift _ (swap_chart hp)
    have hn := w.nonzero _ (swap_chart hp)
    simp only [Prod.fst_swap, Prod.snd_swap] at h hn
    rw [Circle.exp_sub, southwest_double, h, swap_vector (f := f) (g := g),
      Mirror.bearing_mul Complex.I_ne_zero (by simpa using hn : conj (outerVector f g p.2 p.1) ≠ 0), bearing_conj hn, div_eq_mul_inv]
  horizontal s hs := by simp only [Prod.swap_prod_mk]; linarith [w.vertical s hs]
  vertical t ht := by simp only [Prod.swap_prod_mk]; linarith [w.horizontal t ht]

def clampProfile (f : ℝ → ℝ) (S x : ℝ) := f (min x S)

theorem clampProfile_cont (S : ℝ) (cf : Continuous f) : Continuous (clampProfile f S) :=
  cf.comp (continuous_id.min continuous_const)

theorem clampProfile_cone (hf : InCone f) (sp : 0 < S) : InCone (clampProfile f S) := by
  refine ⟨fun z hz => hf.1 _ ((min_le_left z S).trans hz), fun z hz => ?_⟩
  have h := hf.2 _ (lt_min hz sp)
  exact ⟨h.1,h.2.trans_le (min_le_left _ _)⟩

private theorem clamp_eq {x : ℝ} (h : x ≤ S) : clampProfile f S x = f x := by
  rw [clampProfile,min_eq_left h]

private theorem clamp_chart {p : ℝ × ℝ} (hp : p ∈ chart (min L S)) : p ∈ chart L :=
  ⟨⟨hp.1.1,hp.1.2.trans (min_le_left _ _)⟩,
    ⟨hp.2.1.1,hp.2.1.2.trans (min_le_left _ _)⟩,hp.2.2⟩

private theorem clamp_vector (hf : InCone f) (hg : InCone g)
    {p : ℝ × ℝ} (hp : p ∈ chart (min L S)) :
    outerVector (clampProfile f S) (clampProfile g S) p.1 p.2 =
      outerVector f g p.1 p.2 := by
  have hs := hp.1.2.trans (min_le_right _ _)
  have ht := hp.2.1.2.trans (min_le_right _ _)
  have hn := add_nonneg (nonnegative_height hf p.1) (nonnegative_height hg p.2)
  unfold outerVector changes leftChange rightChange
  rw [clamp_eq hs, clamp_eq ht, clamp_eq ((sub_le_self _ hn).trans hs),
    clamp_eq ((sub_le_self _ hn).trans ht)]

def CornerLift.clampOuter (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (_sp : 0 < S) :
    CornerLift (outerVector (clampProfile f S) (clampProfile g S)) (min L S) where
  angle := w.angle
  continuous := w.continuous.mono (fun _ hp => clamp_chart hp)
  nonzero p hp := by rw [clamp_vector hf hg hp]; exact w.nonzero _ (clamp_chart hp)
  lift p hp := by rw [clamp_vector hf hg hp]; exact w.lift _ (clamp_chart hp)
  horizontal s hs := w.horizontal s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  vertical t ht := w.vertical t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩

private def clip (S u : ℝ) := max 0 (min u S)

private theorem clip_mem (sp : 0 < S) (u : ℝ) : clip S u ∈ Icc 0 S :=
  ⟨le_max_left _ _,max_le sp.le (min_le_right _ _)⟩

private theorem clip_val (hf : InCone f) (u : ℝ) :
    clampProfile f S u = f (clip S u) := by
  unfold clampProfile clip
  rcases le_total 0 (min u S) with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,hf.1 _ h,hf.1 0 le_rfl]

private theorem clip_order {u v : ℝ} (h : u ≤ v) :
    clip S u ≤ clip S v ∧ clip S v - clip S u ≤ v-u := by
  refine ⟨max_le_max le_rfl (min_le_min h le_rfl),?_⟩
  unfold clip
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem clampProfile_lip (hf : InCone f) (sp : 0 < S)
    (lip : ∀ u ∈ Icc 0 S, ∀ v ∈ Icc 0 S, |f u - f v| ≤ |u-v|) :
    ∀ u v, |clampProfile f S u - clampProfile f S v| ≤ |u-v| := by
  intro u v
  rw [clip_val hf,clip_val hf]
  apply (lip _ (clip_mem sp u) _ (clip_mem sp v)).trans
  wlog h : u ≤ v generalizing u v
  · rw [abs_sub_comm,abs_sub_comm u]
    exact this v u (le_of_not_ge h)
  have c := clip_order (S := S) h
  rw [abs_of_nonpos (sub_nonpos.mpr c.1),abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [c.2]

theorem clampProfile_rise (hf : InCone f) (sp : 0 < S)
    (rise : ∀ u ∈ Icc 0 S, ∀ v ∈ Icc 0 S, u ≤ v → f v - f u ≤ 2/3 * (v-u)) :
    RiseBound (clampProfile f S) := by
  intro u v h
  rw [clip_val hf,clip_val hf]
  have c := clip_order (S := S) h
  exact (rise _ (clip_mem sp u) _ (clip_mem sp v) c.1).trans
    (mul_le_mul_of_nonneg_left c.2 (by norm_num))

theorem profile_primitive (cf : Continuous f) : ∃ F : ℝ → ℝ, ∀ z, HasDerivAt F (f z) z :=
  ⟨fun z => ∫ x in (0:ℝ)..z, f x, fun z =>
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 z)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt⟩

end SquarePeg.ArcReturn.PairedDepths
end
