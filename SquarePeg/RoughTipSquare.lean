import SquarePeg.TipBarrier
import SquarePeg.TipLocalization
import SquarePeg.TipReversal
import SquarePeg.RecordTip

/-!
# Squares with exceptional two-arm tips

The ordinary points only require a weakly monotone local projection.
At a tip the two arms can use different projections. A separating
height coordinate and the restriction on repeated pairs of ordinates
in `RecordTip.Graphs` suffice there. Neither a modulus of continuity
nor a length bound for the curve enters the statement.
-/

noncomputable section
namespace SquarePeg.RoughTipSquare
open Set Metric Real Exchange ChartBundle PolygonChart JordanChart
  InvariantFour TipPatch TipRecords ShortRectangles

variable {γ : ℝ → ℂ} {t : ℝ}

def Weak (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∃ w : ℂ, w ≠ 0 ∧
    MonotoneOn (fun x => (w * γ x).re) U

def Local (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  Weak γ t ∨ Stops γ t ∨ ∃ r : ℝ, 0 < r ∧ Straddles γ t r ∧ Records γ t r

theorem weak_stop (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (h : Weak γ t) : Stops γ t := by
  obtain ⟨U,ho,ht,w,hw,hmono⟩ := h
  obtain ⟨R,hR,sub⟩ := Metric.isOpen_iff.mp ho t ht
  obtain ⟨r,hr,e⟩ := exists_between (lt_min hR (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨sr,lim⟩ := lt_min_iff.mp e
  have exclude (a b d c : ℝ) (ha : t-r < a) (hc : c < t+r)
      (arc : OnArc γ a b d c) : False := by
    obtain ⟨u,v,s,z,hm,hl⟩ := arc
    have inc : Icc a c ⊆ U := by
      intro x hx
      apply sub
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [hx.1,hx.2,sr,ha,hc]
    obtain ⟨hlen,hperp⟩ := long_geometry hm hl
    exact hn (FlatRectangle.square D.cont u v s
      (D.inj a b u (by linarith)) (D.inj b d v (by linarith)) hm hlen hperp hw
      (hmono.mono inc))
  refine ⟨r,hr,lim,?_,?_⟩
  · intro a b d c ha hc h
    exact (exclude a b d c ha hc h).elim
  intro δ hδ
  refine ⟨δ,hδ,?_⟩
  rintro S hS _ ⟨q,hq,_⟩
  obtain ⟨a,b,d,c,ha,hc,arc,_⟩ := hS hq
  exact (exclude a b d c ha hc arc).elim

theorem reversed (h : Local γ (1-t)) : Local (reverse γ) t := by
  rcases h with h|h|⟨r,hr,hs,hR⟩
  · obtain ⟨U,ho,ht,w,hw,hm⟩ := h
    refine Or.inl ⟨(fun x => 1-x) ⁻¹' U,ho.preimage (continuous_const.sub continuous_id),
      ht,-w,neg_ne_zero.mpr hw,?_⟩
    intro x hx y hy hxy
    simp only [neg_mul,Complex.neg_re,neg_le_neg_iff]
    exact hm hy hx (sub_le_sub_left hxy 1)
  · exact Or.inr (Or.inl (TipReversal.reversed h))
  · exact Or.inr (Or.inr ⟨r,hr,TipReversal.reversed_records hs hR⟩)

theorem from_chart (D : ChartData γ) (h : ∀ t, Local γ t) :
    HasCenteredSquare (range γ) := by
  by_contra hn
  apply TipLocalization.square D hn
  intro t
  rcases h t with hw|hs|hr
  · exact weak_stop D hn hw
  · exact hs
  · exact TipBarrier.stop_of_records D hn hr

/-- Local alternatives can be selected before orienting the curve. -/
theorem of_local (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (h : ∀ t, Local γ t) : HasCenteredSquare (range γ) := by
  rcases oriented_chart hc hp hi with ⟨⟨D⟩⟩|⟨⟨D⟩⟩
  · exact from_chart D h
  · rw [← range_reverse γ]
    exact from_chart D (fun t => reversed (h (1-t)))

theorem square (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (h : ∀ t, Weak γ t ∨ RecordTip.Graphs γ t) :
    HasCenteredSquare (range γ) := by
  apply of_local hc hp hi
  intro t
  exact (h t).imp_right (fun h' => Or.inr (RecordTip.records hc h'))

/-- A geometric statement for embeddings of the circle. -/
theorem square_circle {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (h : ∀ t, Weak (fun s => Γ (Circle.exp (2 * π * s))) t ∨
      RecordTip.Graphs (fun s => Γ (Circle.exp (2 * π * s))) t) :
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

end SquarePeg.RoughTipSquare
end
