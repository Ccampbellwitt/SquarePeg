import SquarePeg.JoinedContacts

/-! Extending the moving arc past its upper endpoint. Positive horizontal
separation suffices to drop the restriction on relative height. -/

noncomputable section
namespace SquarePeg.Oblique
open Set Grid Support Exchange SideIndex AlignedIncidence FluxBridge GapDeformation
open ChartBundle InvariantFour MidpointMargin
open scoped unitInterval

private theorem coord_le (z : ℂ) : z.re ≤ ‖z‖ ∧ z.im ≤ ‖z‖ :=
  ⟨(le_abs_self _).trans (Complex.abs_re_le_norm _),
   (le_abs_self _).trans (Complex.abs_im_le_norm _)⟩

private theorem norm_lower (z : ℂ) :
    z.re ≤ ‖z‖ ∧ z.im ≤ ‖z‖ ∧ -z.im ≤ ‖z‖ ∧ -z.re ≤ ‖z‖ :=
  ⟨(coord_le z).1,(coord_le z).2,(neg_le_abs _).trans (Complex.abs_im_le_norm _),
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)⟩

theorem horizontal_margin {B U : ℂ} {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sep : η ≤ U.re - B.re) :
    MidpointMargin.Separated ((B,U),Q B U a b,P B U a b) (2*η) := by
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


theorem from_initial (F : Cube → ℂ) (cf : Continuous F)
    (ini : ∀ p, F (0,p) = 0 → DiagonalMeans.Inside p)
    (jump : DiagonalMeans.circulation (fun p => F (0,p)) ≠ 0)
    (exit : ∀ p : Cube, F p = 0 → Outer p → p.2.2 = 0) :
    Bridges {p | F p = 0} {p | p.1 = 0} {p | p.2.2 = 0} := by
  let g := fun _ : Cube => (1 : ℝ)
  have eq : Active F g = {p | F p = 0} := by ext; simp [Active,g]
  rw [← eq]
  have cp : IsCompact (Active F g) := eq.symm ▸ (isClosed_eq cf continuous_const).isCompact
  refine join_motions F g (fun p => (0,p.2)) id cf continuous_const (by fun_prop)
    continuous_id cp (fun _ => rfl) (fun p h => ⟨ini p h,zero_lt_one⟩) jump _ _
    (isClosed_eq continuous_fst continuous_const)
    (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)
    (fun _ _ _ => rfl) ?_
  intro p act ex
  exact exit p act.1 (ex.resolve_left one_ne_zero)

end SquarePeg.Oblique
