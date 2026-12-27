import SquarePeg.LongSweep

/-!
# Rectangle, rhombus and collinear configurations along the long-side sweep

The middle direction gives a principal rectangle. At either endpoint the
side lengths agree. If an endpoint lies outside the principal half turn,
the same connected set contains a collinear parallelogram with strictly
shorter second side, in the direction determined by that endpoint.
-/

noncomputable section
namespace SquarePeg.SweepExits
open Set Real Exchange ChartBundle InvariantFour TurnLabels MeanCorner
  CornerShape PrincipalRays LongSweep AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {S : Set Four} {q : Four} {u : ℝ}

theorem rectangle (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (h : Allowed D q) (s : Shape D q PrincipalSweep.mid) : OrderedRectangle D q := by
  rw [Shape, LongSweep.center] at s
  exact rectangle_of_ray D hn h.1 h.2.1 h.2.2.1 s

theorem lower (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (h : Allowed D q) (s : Shape D q 0) :
    ‖side (rot q)‖ = ‖side q‖ ∧ meanLift D q < 1/4 := by
  rw [Shape, start] at s
  have re : prodDiff q = 0 := by simpa [corner] using congrArg Complex.re s
  have im : meanLift D q - 1/4 = -‖corner D q‖ := by
    simpa [corner] using congrArg Complex.im s
  exact ⟨equal_sides h.2.1 re, sub_neg.mp
    (im.trans_lt (neg_neg_of_pos (norm_pos_iff.mpr (corner_ne D hn h.1 h.2.1))))⟩

theorem upper (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (h : Allowed D q) (s : Shape D q 1) :
    ‖side (rot q)‖ = ‖side q‖ ∧ 1/4 < meanLift D q := by
  rw [Shape, finish] at s
  have re : prodDiff q = 0 := by simpa [corner] using congrArg Complex.re s
  have im : meanLift D q - 1/4 = ‖corner D q‖ := by
    simpa [corner] using congrArg Complex.im s
  exact ⟨equal_sides h.2.1 re, sub_pos.mp
    (im.symm ▸ norm_pos_iff.mpr (corner_ne D hn h.1 h.2.1))⟩

/-- A collinear configuration at one of the two principal branch endpoints. -/
def Flat (D : ChartData γ) (u : ℝ) (q : Four) : Prop :=
  Allowed D q ∧ (u = 0 ∨ u = 1/2) ∧ meanLift D q = u ∧ ‖side (rot q)‖ < ‖side q‖

theorem flat (D : ChartData γ) (ha : Allowed D q) (hu : u = 0 ∨ u = 1/2)
    (he : meanLift D q = u) : Flat D u q := by
  refine ⟨ha,hu,he,ha.2.2.2.lt_of_ne ?_⟩
  intro eq
  have hp : prodDiff q = 0 := by rw [LongSweep.diff ha.2.1,eq,sub_self]
  obtain ⟨h₀,h₁⟩ := meanLift_ne_endpoints D ha.1 hp
  exact hu.elim (fun h => h₀ (he.trans h)) (fun h => h₁ (he.trans h))

private theorem ratio (D : ChartData γ) (h : Flat D u q) :
    ∃ k ∈ Ioo (0:ℝ) 1, side (rot q) =
      (k:ℂ) * (Circle.exp (2 * π * u) : ℂ) * side q := by
  have hp := norm_pos_iff.mpr (side_ne D h.1.1)
  have hr := norm_pos_iff.mpr (side_ne D (ordered_rot D h.1.1))
  have e : bearing (side (rot q)) = Circle.exp (2 * π * u) * bearing (side q) := by
    apply div_eq_iff_eq_mul.mp
    rw [← exp_turn D h.1.1, ← meanLift_eq_turn D h.1.2.2.1, h.2.2.1]
  have rad (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
  refine ⟨‖side (rot q)‖ / ‖side q‖, ⟨div_pos hr hp, (div_lt_one hp).mpr h.2.2.2⟩, ?_⟩
  conv_lhs => rw [← rad (side (rot q)), e, Circle.coe_mul]
  conv_lhs => rw [← div_mul_cancel₀ ‖side (rot q)‖ hp.ne', Complex.ofReal_mul]
  conv_rhs => rhs; rw [← rad (side q)]
  ring

theorem parallel (D : ChartData γ) (h : Flat D 0 q) :
    ∃ k ∈ Ioo (0:ℝ) 1, side (rot q) = (k:ℂ) * side q := by
  obtain ⟨k,hk,e⟩ := ratio D h
  exact ⟨k,hk,by simpa only [mul_zero,Circle.exp_zero,Circle.coe_one,mul_one] using e⟩

theorem antiparallel (D : ChartData γ) (h : Flat D (1/2) q) :
    ∃ k ∈ Ioo (0:ℝ) 1, side (rot q) = -(k:ℂ) * side q := by
  obtain ⟨k,hk,e⟩ := ratio D h
  rw [show 2 * π * (1/2) = π by ring,Circle.coe_exp,Complex.exp_pi_mul_I,mul_neg_one] at e
  exact ⟨k,hk,e⟩

theorem flat_between (D : ChartData γ) (ks : IsConnected S)
    (ok : ∀ q ∈ S, Allowed D q) (hu : u = 0 ∨ u = 1/2)
    {p q : Four} (hp : p ∈ S) (hq : q ∈ S)
    (low : meanLift D p ≤ u) (high : u ≤ meanLift D q) : ∃ z ∈ S, Flat D u z := by
  have hc : ContinuousOn (meanLift D) S :=
    (continuous_meanLift D).mono (fun x hx => (ok x hx).1)
  obtain ⟨z,hz,ez⟩ := ks.isPreconnected.intermediate_value hp hq hc
    (show u ∈ Icc (meanLift D p) (meanLift D q) from ⟨low,high⟩)
  exact ⟨z,hz,flat D (ok z hz) hu ez⟩

/-- The three directions occur on one set. Either endpoint rhombus on a
nonprincipal branch forces a flat configuration on that same set. -/
theorem exits (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (ks : IsConnected S) (ok : ∀ q ∈ S, Allowed D q)
    (h : ∀ f : Four → I, Continuous f → ∃ q ∈ S, Shape D q (f q)) :
    (∃ q ∈ S, OrderedRectangle D q) ∧
    (∃ q ∈ S, ‖side (rot q)‖ = ‖side q‖ ∧ meanLift D q < 1/4 ∧
      (OrderedRhombus D 0 q ∨ (meanLift D q ≤ 0 ∧ ∃ p ∈ S, Flat D 0 p))) ∧
    (∃ q ∈ S, ‖side (rot q)‖ = ‖side q‖ ∧ 1/4 < meanLift D q ∧
      (OrderedRhombus D (1/2) q ∨ (1/2 ≤ meanLift D q ∧ ∃ p ∈ S, Flat D (1/2) p))) := by
  obtain ⟨m,hm,sm⟩ := h (fun _ => PrincipalSweep.mid) continuous_const
  have rect := rectangle D hn (ok m hm) sm
  have em : meanLift D m = 1/4 := (meanLift_eq_turn D rect.1).trans rect.2.2.1
  refine ⟨⟨m,hm,rect⟩,?_,?_⟩
  · obtain ⟨q,hq,sq⟩ := h (fun _ => 0) continuous_const
    have a := ok q hq
    obtain ⟨eq,lt⟩ := lower D hn a sq
    refine ⟨q,hq,eq,lt,?_⟩
    rcases lt_or_ge 0 (meanLift D q) with hp | hf
    · have hi : meanLift D q ∈ Ioo (0:ℝ) (1/2) := ⟨hp,by linarith only [lt]⟩
      have sign := (imbalance_sign D a.1 a.2.1 a.2.2.1 hi).1.mpr lt
      exact Or.inl ⟨a.2.2.1,eq,hi,mul_pos (by norm_num) sign⟩
    exact Or.inr ⟨hf,flat_between D ks ok (Or.inl rfl) hq hm hf (by rw [em]; norm_num)⟩
  · obtain ⟨q,hq,sq⟩ := h (fun _ => 1) continuous_const
    have a := ok q hq
    obtain ⟨eq,gt⟩ := upper D hn a sq
    refine ⟨q,hq,eq,gt,?_⟩
    rcases lt_or_ge (meanLift D q) (1/2) with hp | hf
    · have hi : meanLift D q ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [gt],hp⟩
      have sign := (imbalance_sign D a.1 a.2.1 a.2.2.1 hi).2.mpr gt
      exact Or.inl ⟨a.2.2.1,eq,hi,mul_pos_of_neg_of_neg (by norm_num) sign⟩
    exact Or.inr ⟨hf,flat_between D ks ok (Or.inr rfl) hm hq (by rw [em]; norm_num) hf⟩

end SquarePeg.SweepExits
