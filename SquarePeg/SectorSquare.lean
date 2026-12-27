import SquarePeg.SectorTests
import SquarePeg.RoughTipSquare

/-!
# Square Peg with radial height conditions at rough tips

The graph condition may be checked in either traversal order, before
choosing the positive Jordan chart. Only the inward-facing orientation
can support the required ordered quarter-turn rectangle.
-/

noncomputable section
namespace SquarePeg.SectorSquare
open Set Real Exchange ChartBundle InvariantFour JordanChart PolygonChart
  TurnLabels AlignedIncidence LocalizedSweep PatchCompact ProjectedAngles
  SectorTip SectorTests

variable {γ : ℝ → ℂ} {t r : ℝ} {q : Four} {w : ℂ}

theorem down (D : ChartData γ) (ho : Ordered γ q) (ht : turn D q = 1/4)
    (hp : 0 < west w q) : 0 < drop w q := by
  have e : bearing (side (rot q)) = Circle.exp (2 * π * (1/4)) * bearing (side q) := by
    apply div_eq_iff_eq_mul.mp
    rw [← ht,exp_turn D ho]
  have rad (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
  have v : (‖side q‖ : ℂ) * (w * side (rot q)) =
      (‖side (rot q)‖ : ℂ) * (Complex.I * (w * side q)) := by
    have he : (Circle.exp (2 * π * (1/4)) : ℂ) = Complex.I := by
      rw [show 2 * π * (1/4) = π/2 by ring, Circle.coe_exp,Complex.ofReal_div,
        Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]
    conv_lhs => rhs; rw [← rad (side (rot q)),e,Circle.coe_mul,he]
    conv_rhs => rhs; rw [← rad (side q)]
    ring
  have vi := congrArg Complex.im v
  rw [Complex.im_ofReal_mul,Complex.im_ofReal_mul,Complex.I_mul_im] at vi
  have pos : 0 < ‖side (rot q)‖ * west w q :=
    mul_pos (norm_pos_iff.mpr (side_ne D (ordered_rot D ho))) hp
  apply pos_of_mul_pos_right _ (norm_nonneg (side q))
  unfold west at pos
  unfold drop
  linarith only [pos,vi]

theorem flipped (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs (reverse γ) (1-t) r w) : False := by
  obtain ⟨δ,hδ,all⟩ := RectangleLocation.exact_sizes (stationary D hn st) g.pos
  obtain ⟨_,⟨a,b,d,c,ha,hc,⟨ab,bd,dc,ca,hm,_⟩,rfl⟩,quarters,_⟩ :=
    all δ ⟨hδ,le_rfl⟩
  let p : Four := ((γ c,γ d),(γ b,γ a))
  have loc : ClosedPatch (reverse γ) (1-t) r p := by
    refine ⟨1-c,1-d,1-b,1-a,by linarith,by linarith,by linarith,
      by linarith,by linarith,by linarith,?_⟩
    simp [p,reverse]
  have mid : Midpoint p := by
    simp only [p,Midpoint]
    linear_combination -hm
  obtain ⟨_,_,_,_,h⟩ := placed g loc mid
  obtain ⟨west',drop'⟩ := h.positive g
  have e : side p = side ((γ a,γ b),(γ d,γ c)) := by
    simp only [p,side]
    linear_combination -hm
  unfold west at west'
  rw [e] at west'
  have south := down D (q := ((γ a,γ b),(γ d,γ c))) (w := w)
    ⟨a,b,d,c,ab,bd,dc,ca,rfl⟩ quarters.1 west'
  simp only [p,drop,side,rot,mul_sub,Complex.sub_im] at drop' south
  linarith only [drop',south]

/-- Use either a one-arm test, a two-arm test, or a height interval. -/
def Tip (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ r < (1/4:ℝ), ∃ w, Graphs γ t r w ∧ Obstruction γ t r w

def Local (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  RoughTipSquare.Local γ t ∨ Tip γ t ∨ Tip (reverse γ) (1-t)

theorem reversed (h : Local γ (1-t)) : Local (reverse γ) t := by
  rcases h with h|h|h
  · exact Or.inl (RoughTipSquare.reversed h)
  · right; right
    have e : reverse (reverse γ) = γ := by funext x; simp [reverse]
    rwa [e]
  · exact Or.inr (Or.inl (by simpa using h))

theorem rough (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) (st : Site D t)
    (h : RoughTipSquare.Local γ t) : False := by
  have s : TipPatch.Stops γ t := by
    rcases h with hw|hs|hr
    · exact RoughTipSquare.weak_stop D hn hw
    · exact hs
    · exact TipBarrier.stop_of_records D hn hr
  obtain ⟨_,hr,_,_,bar⟩ := s
  exact RectangleLocation.no_barrier (stationary D hn st) hr bar

theorem exclude (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) (st : Site D t)
    (h : Local γ t) : False := by
  rcases h with h|⟨r,hr,w,g,e⟩|⟨r,_,w,g,_⟩
  · exact rough D hn st h
  · exact SectorTests.exclude D hn st g hr e
  · exact flipped D hn st g

theorem from_chart (D : ChartData γ) (h : ∀ t, Local γ t) :
    HasCenteredSquare (range γ) := by
  by_contra hn
  obtain ⟨t,st⟩ := site D hn
  exact exclude D hn st (h t)

theorem square (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (h : ∀ t, Local γ t) : HasCenteredSquare (range γ) := by
  rcases oriented_chart hc hp hi with ⟨⟨D⟩⟩|⟨⟨D⟩⟩
  · exact from_chart D h
  · rw [← range_reverse γ]
    exact from_chart D (fun t => reversed (h (1-t)))

/-- A geometric statement for embeddings of the circle. -/
theorem square_circle {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (h : ∀ t, Local (fun s => Γ (Circle.exp (2 * π * s))) t) :
    HasCenteredSquare (range Γ) := by
  let g : ℝ → ℂ := fun t => Γ (Circle.exp (2 * π * t))
  obtain ⟨D⟩ := chartData_unitCircle
  have cg : Continuous g :=
    hc.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have pg : Function.Periodic g 1 := by
    intro t
    simp [g,mul_add,Circle.exp_add,Circle.exp_two_pi]
  have ig : ∀ u v : ℝ, u < v → v < u + 1 → g u ≠ g v := by
    intro u v hu hv e
    exact D.inj u v hu hv (congrArg (fun z : Circle => (z : ℂ)) (hi e))
  obtain ⟨o,v,nz,⟨a,ha⟩,⟨b,hb⟩,⟨c,hd⟩,⟨d,he⟩⟩ := square cg pg ig h
  exact ⟨o,v,nz,⟨_,ha⟩,⟨_,hb⟩,⟨_,hd⟩,_,he⟩

end SquarePeg.SectorSquare
end
