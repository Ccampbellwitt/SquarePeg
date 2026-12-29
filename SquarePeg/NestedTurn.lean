import SquarePeg.NestedChain
import SquarePeg.InteriorContacts
import SquarePeg.InteriorTurn
import SquarePeg.ExteriorTurn

/-! # A connected sweep of nonacute turns cannot shrink over a fixed interval -/

noncomputable section
namespace SquarePeg.Nested
open Set SidePasting Transport ChartBundle
open Real InvariantFour TurnLabels

variable {γ : ℝ → ℂ}

private theorem large_turn (D : ChartData γ) {q : InvariantFour.Four} (ho : TurnLabels.Ordered γ q)
    (hd : sideDot q ≤ 0) : 1/4 ≤ |turn D q| := by
  rw [sideDot_eq D ho] at hd
  by_contra! h
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have hc : 0 < cos (2 * π * turn D q) := by
    apply cos_pos_of_mem_Ioo
    exact ⟨by linarith only [mul_lt_mul_of_pos_left hl two_pi_pos],
      by linarith only [mul_lt_mul_of_pos_left hr two_pi_pos]⟩
  exact hd.not_lt (mul_pos (mul_pos (norm_pos_iff.mpr (side_ne D ho))
    (norm_pos_iff.mpr (side_ne D (ordered_rot D ho)))) hc)

/-- The middle mark crosses both an interior disk contact and an exterior
disk contact. Their local cuts force opposite signs for the lifted turn. -/
theorem short_sweep (D : ChartData γ) {b c : ℝ} (lt : b < c) :
    ∃ ε > (0:ℝ), ∀ {X : Type*} [TopologicalSpace X] [ConnectedSpace X] (u v w : X → ℝ),
      Continuous u → Continuous v → Continuous w →
      (∀ x, u x < v x ∧ v x < w x ∧ w x - u x < ε) →
      (∀ x, ((γ (v x) - γ (u x)).re * (γ (w x) - γ (v x)).re +
        (γ (v x) - γ (u x)).im * (γ (w x) - γ (v x)).im) ≤ 0) →
      (∃ x, v x ≤ b + ε) → (∃ x, c - ε ≤ v x) → False := by
  let r := (c-b)/3
  have hr : 0 < r := by unfold r; linarith
  have gap : b+r < c-r := by unfold r; linarith
  obtain ⟨y,hy,iy⟩ := InteriorContacts.dense D gap
  obtain ⟨z,hz,ez⟩ := InteriorContacts.dense_exterior D gap
  obtain ⟨s,hs,ys⟩ := InteriorTurn.cut D iy
  obtain ⟨t,ht,zt⟩ := ExteriorTurn.cut D ez
  let ε := min (min s t) (min r 1)
  have e₁ : ε ≤ min s t := min_le_left _ _
  have e₂ : ε ≤ min r 1 := min_le_right _ _
  have er := e₂.trans (min_le_left _ _)
  have eo := e₂.trans (min_le_right _ _)
  refine ⟨ε,lt_min (lt_min hs ht) (lt_min hr one_pos),?_⟩
  rintro X _ _ u v w cu cv cw ord dot ⟨l,hl⟩ ⟨h,hh⟩
  have hit {a : ℝ} (ha : a ∈ Ioo (b+r) (c-r)) : a ∈ range v :=
    intermediate_value_univ l h cv (show a ∈ Icc _ _ from
      ⟨by linarith only [hl,er,ha.1], by linarith only [hh,er,ha.2]⟩)
  let q : X → InvariantFour.Four := fun x => ((γ (u x),γ (v x)),(γ (w x),γ ((w x + u x + 1)/2)))
  have cq : Continuous q := by
    unfold q
    exact ((D.cont.comp cu).prodMk (D.cont.comp cv)).prodMk
      ((D.cont.comp cw).prodMk (D.cont.comp (by fun_prop)))
  have ho (x : X) : TurnLabels.Ordered γ (q x) := by
    obtain ⟨a,d,m⟩ := ord x
    exact ⟨u x,v x,w x,(w x + u x + 1)/2,a,d,by linarith,by linarith,rfl⟩
  have ct := (continuous_turn D).comp_continuous cq ho
  have bound (x : X) := large_turn D (ho x) (dot x)
  obtain ⟨i,hi⟩ := hit hy
  obtain ⟨j,hj⟩ := hit hz
  have neg : turn D (q i) < 1/4 := by
    obtain ⟨a,d,m⟩ := ord i
    have es := e₁.trans (min_le_left _ _)
    unfold q
    rw [hi]
    apply ys
    all_goals linarith
  have pos : -(1/4) < turn D (q j) := by
    obtain ⟨a,d,m⟩ := ord j
    have et := e₁.trans (min_le_right _ _)
    unfold q
    rw [hj]
    apply zt
    all_goals linarith
  have hn := (le_abs'.mp (bound i)).resolve_right neg.not_le
  have hp := (le_abs'.mp (bound j)).resolve_left pos.not_le
  obtain ⟨x,hx⟩ := intermediate_value_univ i j ct
    (show (0 : ℝ) ∈ Icc (turn D (q i)) (turn D (q j)) from
      ⟨by linarith only [hn], by linarith only [hp]⟩)
  change turn D (q x) = 0 at hx
  have hbad := bound x
  rw [hx, abs_zero] at hbad
  norm_num at hbad

end SquarePeg.Nested
end
