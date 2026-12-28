import SquarePeg.PairedDepthsOuter

/-! Algebra and side exclusions for the degree transfer. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g : ℝ → ℝ} {s t h x r η a b L : ℝ}

theorem suspension_bound (hf : InCone f) (hg : InCone g)
    (rp : 0 < r) (xp : 0 < x) (en : 0 ≤ η)
    (eq : h = η*(f (r+h)+g (x+h)) + (1-η)*(f r+g x))
    (p : leftChange f (r+h) (x+h) h = 0)
    (q : rightChange g (r+h) (x+h) h ≤ 0) :
    h ≤ f r+g x ∧ h < r+x := by
  unfold leftChange at p
  unfold rightChange at q
  rw [add_sub_cancel_right] at p q
  have d : f (r+h)+g (x+h) ≤ f r + g x := by linarith
  have z : h ≤ f r+g x := by
    linarith only [eq,mul_le_mul_of_nonneg_left d en]
  exact ⟨z,by linarith [(hf.2 r rp).2,(hg.2 x xp).2]⟩

theorem axes_excluded (hf : InCone f) (hg : InCone g)
    (rn : 0 ≤ r) (xn : 0 ≤ x) (hp : 0 < h)
    (p : leftChange f (r+h) (x+h) h ≤ 0)
    (q : rightChange g (r+h) (x+h) h ≤ 0) : 0 < r ∧ 0 < x := by
  unfold leftChange at p
  unfold rightChange at q
  rw [add_sub_cancel_right] at p q
  constructor
  · rcases xn.eq_or_lt with ex|px
    · by_contra! n
      linarith [hg.1 x (by linarith),(hg.2 (x+h) (by linarith)).1]
    linarith [(hg.2 x px).2,nonnegative_height hg (x+h)]
  · rcases rn.eq_or_lt with er|pr
    · linarith [hf.1 r (by linarith),(hf.2 (r+h) (by linarith)).1]
    linarith [(hf.2 r pr).2,nonnegative_height hf (r+h)]

theorem adjusted_diagonal (f g : ℝ → ℝ) (s t h : ℝ) :
    h - (f s+g t) + rightChange g s t h = 2*h+(t-h)-s-f s-g (t-h) := by
  unfold rightChange
  ring

theorem mixed_left_edge (hf : InCone f)
    (fs : RecordAt f s) (gx : RecordAt (fun y => y+g y) b)
    (m : s-f s = b+g b) (hx : x ∈ Icc 0 b) (hn : 0 ≤ h)
    (eq : 2*h+x-s-f s-g x = 0) :
    0 ≤ leftChange f s (x+h) h := by
  have bound : f (s-h) ≤ f s := by
    rcases le_or_gt (s-h) 0 with n|p
    · rw [hf.1 _ n]
      exact nonnegative_height hf s
    exact fs (s-h) ⟨p.le,by linarith⟩
  have u : x+g x ≤ b+g b := gx x hx
  unfold leftChange
  linarith

theorem mixed_right_edge (hf : InCone f) (hg : InCone g)
    (fs : RecordAt (fun y => y-f y) a)
    (gx : ∀ t ∈ Icc x L, g x ≤ g t) (m : a-f a = x+g x)
    (hs : s ∈ Icc 0 a) (tl : x+h ≤ L)
    (eq : 2*h+x-s-f s-g x = 0) :
    0 ≤ rightChange g s (x+h) h := by
  unfold rightChange
  rw [add_sub_cancel_right]
  rcases le_or_gt 0 h with hn|hn
  · have u : s-f s ≤ a-f a := fs s hs
    linarith [gx (x+h) ⟨by linarith,tl⟩]
  linarith [nonnegative_height hf s,nonnegative_height hg (x+h)]

end SquarePeg.ArcReturn.PairedDepths
