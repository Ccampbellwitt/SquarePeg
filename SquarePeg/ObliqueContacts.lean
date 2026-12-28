import SquarePeg.JumpFlux
import SquarePeg.MovingVertex
import SquarePeg.MidpointMargin

/-! Four contacts with a moving oblique base. Each prediction is displaced
by one of two complementary vectors. All coordinates are in the fixed
support frame. -/

noncomputable section
namespace SquarePeg.Oblique
open Set Grid Support Exchange SideIndex AlignedIncidence FluxBridge
open ChartBundle InvariantFour MidpointMargin
open scoped unitInterval

def P (B U : ℂ) (a b : ℝ) : ℂ := first B U + ⟨-a,b⟩
def Q (B U : ℂ) (a b : ℝ) : ℂ := second B U + ⟨b,a⟩

theorem coords (B U : ℂ) (a b : ℝ) :
    (P B U a b).re = B.re + (B.im - U.im) - a ∧
    (P B U a b).im = B.im + (U.re - B.re) + b ∧
    (Q B U a b).re = U.re + (B.im - U.im) + b ∧
    (Q B U a b).im = U.im + (U.re - B.re) + a := by
  simp [P,Q,first,second]
  ring_nf

theorem diagonal (B U : ℂ) (a b : ℝ) :
    P B U a b - U = Complex.I * (Q B U a b - B) := by
  apply Complex.ext <;> simp [P,Q,first,second] <;> ring

theorem difference (B U : ℂ) (a b : ℝ) :
    U + P B U a b - B - Q B U a b = (⟨-(a+b),b-a⟩ : ℂ) := by
  apply Complex.ext <;> simp [P,Q,first,second] <;> ring

theorem midpoint_bound (B U : ℂ) (a b : ℝ) :
    a+b ≤ 2 * ‖(U + P B U a b)/2 - (B + Q B U a b)/2‖ := by
  rw [show (U + P B U a b)/2 - (B + Q B U a b)/2 =
      (U + P B U a b - B - Q B U a b)/2 by ring, difference, norm_div]
  have h := Complex.abs_re_le_norm (⟨-(a+b),b-a⟩ : ℂ)
  simp only [abs_neg] at h
  rw [show ‖(2 : ℂ)‖ = (2:ℝ) by norm_num]
  linarith [le_abs_self (a+b)]

private theorem coord_le (z : ℂ) : z.re ≤ ‖z‖ ∧ z.im ≤ ‖z‖ :=
  ⟨(le_abs_self _).trans (Complex.abs_re_le_norm _),
   (le_abs_self _).trans (Complex.abs_im_le_norm _)⟩

private theorem norm_lower (z : ℂ) :
    z.re ≤ ‖z‖ ∧ z.im ≤ ‖z‖ ∧ -z.im ≤ ‖z‖ ∧ -z.re ≤ ‖z‖ :=
  ⟨(coord_le z).1,(coord_le z).2,(neg_le_abs _).trans (Complex.abs_im_le_norm _),
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)⟩

theorem separated {B U : ℂ} {a b η : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : B.re ≤ U.re) (hd : U.im ≤ B.im)
    (sep : η ≤ (U.re-B.re)+(B.im-U.im)) :
    MidpointMargin.Separated ((B,U),Q B U a b,P B U a b) η := by
  obtain ⟨p,x,q,y⟩ := coords B U a b
  unfold MidpointMargin.Separated firstDiag secondDiag
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have lower := norm_lower (U - B)
    simp only [Complex.sub_im,Complex.sub_re] at lower
    linarith
  · have lower := norm_lower (Q B U a b - U)
    simp only [Complex.sub_im,Complex.sub_re] at lower
    linarith
  · have lower := norm_lower (Q B U a b - P B U a b)
    simp only [Complex.sub_im,Complex.sub_re] at lower
    linarith
  · have lower := norm_lower (P B U a b - B)
    simp only [Complex.sub_im,Complex.sub_re] at lower
    linarith
  · have lower := norm_lower (Q B U a b - B)
    simp only [Complex.sub_im,Complex.sub_re] at lower
    linarith
  · have lower := norm_lower (P B U a b - U)
    simp only [Complex.sub_im,Complex.sub_re] at lower
    linarith

end SquarePeg.Oblique
