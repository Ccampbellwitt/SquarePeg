import SquarePeg.ArcReturnMoving

/-! Scalar geometry for the action on two graphs.
The upper graph is (s,-f(s)), the lower graph is (t,g(t)). -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

def SlopeRange (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u v, ∃ p ∈ Icc (-a) b, f u - f v = p * (u-v)

def armShift (f : ℝ → ℝ) (t x D : ℝ) := D - f (t-D) + f (x-D)

def axisGap (f g : ℝ → ℝ) (t x D : ℝ) := g t + f (t-D) - (t-x)

def endGap (f g : ℝ → ℝ) (t x D : ℝ) := t-x-f (x-D)-g x

variable {f g : ℝ → ℝ} {a b t x D : ℝ}

theorem shift_growth (sf : SlopeRange f a b) (t x : ℝ) {u v : ℝ} (ord : u ≤ v) :
    (1-a-b)*(v-u) ≤ armShift f t x v - armShift f t x u := by
  obtain ⟨p,hp,ep⟩ := sf (t-v) (t-u)
  obtain ⟨q,hq,eq⟩ := sf (x-v) (x-u)
  unfold armShift
  linarith only [ep,eq,mul_le_mul_of_nonneg_right hp.1 (sub_nonneg.mpr ord),
    mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr ord)]

theorem unique_shift (sf : SlopeRange f a b) (ab : a+b < 1) (t x : ℝ) :
    StrictMono (armShift f t x) := by
  intro u v e
  have i := shift_growth sf t x e.le
  linarith [mul_pos (show 0 < 1-a-b by linarith) (sub_pos.mpr e)]

theorem exists_unique_shift (sf : SlopeRange f a b) (ab : a+b < 1)
    (cf : Continuous f) (t x : ℝ) : ∃! D : ℝ, armShift f t x D = 0 := by
  let F := armShift f t x
  let M := (|F 0| + 1) / (1-a-b)
  have hp : 0 < 1-a-b := by linarith
  have mp : 0 < M := by unfold M; positivity
  have me : (1-a-b)*M = |F 0| + 1 := by
    unfold M
    field_simp
  have lo : F (-M) ≤ 0 := by
    have i := shift_growth sf t x (show -M ≤ 0 by linarith)
    change _ ≤ F 0 - F (-M) at i
    linarith [le_abs_self (F 0)]
  have hi : 0 ≤ F M := by
    have i := shift_growth sf t x mp.le
    change _ ≤ F M - F 0 at i
    linarith [neg_le_abs (F 0)]
  have cont : Continuous F := by unfold F armShift; fun_prop
  obtain ⟨u,_,e⟩ := intermediate_value_Icc (show -M ≤ M by linarith)
    cont.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨lo,hi⟩)
  exact ⟨u,e,fun v ev => (unique_shift sf ab t x).injective (ev.trans e.symm)⟩

theorem strict_rescale (sf : SlopeRange f a b) (ab : a+b ≤ 1)
    {c : ℝ} (cp : 0 < c) (cu : c < 1) :
    SlopeRange (fun z => c * f z) (c*a) (c*b) ∧ c*a+c*b < 1 := by
  constructor
  · intro u v
    obtain ⟨p,hp,ep⟩ := sf u v
    refine ⟨c*p,⟨?_,?_⟩,?_⟩
    · linarith [mul_le_mul_of_nonneg_left hp.1 cp.le]
    · exact mul_le_mul_of_nonneg_left hp.2 cp.le
    change c * f u - c * f v = c*p*(u-v)
    rw [← mul_sub, ep, mul_assoc]
  linarith [mul_le_mul_of_nonneg_left ab cp.le]

def InCone (f : ℝ → ℝ) : Prop :=
  (∀ s, s ≤ 0 → f s = 0) ∧ ∀ s, 0 < s → 0 < f s ∧ f s < s

theorem nonnegative_height (hf : InCone f) (s : ℝ) : 0 ≤ f s := by
  rcases le_or_gt s 0 with e|e
  · rw [hf.1 s e]
  exact (hf.2 s e).1.le

theorem positive_first_mark (hf : InCone f) (tp : 0 < t)
    (d : armShift f t x D = 0) : 0 < t-D := by
  unfold armShift at d
  by_contra! h
  linarith [hf.1 _ h,nonnegative_height hf (x-D)]

theorem left_extension (hf : InCone f) (hg : InCone g) (tp : 0 < t)
    (xn : x ≤ 0) (d : armShift f t x D = 0) :
    0 < D ∧ 0 < endGap f g t x D ∧ (x = -t → axisGap f g t x D < 0) := by
  have sp := positive_first_mark hf tp d
  obtain ⟨up,us⟩ := hf.2 _ sp
  have r : x-D ≤ 0 := by
    by_contra! h
    unfold armShift at d
    linarith [(hf.2 _ h).2]
  unfold armShift at d
  unfold endGap axisGap
  rw [hf.1 _ r,hg.1 _ xn]
  exact ⟨by linarith [hf.1 _ r],by linarith,fun i => by linarith [(hg.2 _ tp).2,hf.1 _ r]⟩

theorem south_is_real (hf : InCone f) (hg : InCone g) (tp : 0 < t)
    (d : armShift f t x D = 0) (south : endGap f g t x D ≤ 0) :
    0 < x ∧ 0 < x-D := by
  have xp : 0 < x := by
    by_contra! e
    exact (not_lt.mpr south) (left_extension hf hg tp e d).2.1
  have sp := positive_first_mark hf tp d
  refine ⟨xp,?_⟩
  by_contra! r
  unfold endGap at south
  unfold armShift at d
  linarith [(hf.2 _ sp).2,(hg.2 _ xp).2,hf.1 _ r]

theorem square_from_zero (f g : ℝ → ℝ) {t x D : ℝ} (e : x < t)
    (d : armShift f t x D = 0) (i : axisGap f g t x D = 0)
    (o : endGap f g t x D = 0) :
    let U : ℝ × ℝ := (t-D, -f (t-D))
    let Y : ℝ × ℝ := (x-D, -f (x-D))
    let V : ℝ × ℝ := (t, g t)
    let Q : ℝ × ℝ := (x, g x)
    V-U = (D,t-x) ∧ Y-U = (-(t-x),D) ∧ Q-V = Y-U ∧
      0 < D^2 + (t-x)^2 := by
  unfold armShift at d
  unfold axisGap at i
  unfold endGap at o
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · ext <;> simp; linarith
  · ext <;> simp; linarith
  · ext <;> simp; linarith
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (sub_pos.mpr e))

end SquarePeg.ArcReturn.PairedDepths
