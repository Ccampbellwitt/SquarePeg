import SquarePeg.TrapezoidWidth
import SquarePeg.TipLocalization

/-!
# A local width test for an embedded circle

A hypothetical counterexample has a point with arbitrarily small
four-point sets whose width in every direction exceeds half their
diameter. The sets can even be required to be the unequal-base
trapezoids from the midpoint deformation.
-/

noncomputable section
namespace SquarePeg.WidthSquare
open Set Real Metric Exchange ChartBundle InvariantFour Trapezoid TrapezoidWidth

variable {γ : ℝ → ℂ} {β η : ℝ} {q : Four}

/-- The vertices are pairwise distinct and belong to the indicated set. -/
def On (G : Set ℂ) (q : Four) : Prop :=
  q.1.1 ∈ G ∧ q.1.2 ∈ G ∧ q.2.1 ∈ G ∧ q.2.2 ∈ G ∧
  MovingDefect.Free q ∧ q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2

def Wide (q : Four) : Prop := ∀ w : ℂ, w ≠ 0 → ‖w‖ * diameter q < 2 * spread q w

def Local (G : Set ℂ) (p : ℂ) : Prop :=
  ∃ r > (0:ℝ), ∀ q : Four, On (G ∩ ball p r) q →
    ∃ w : ℂ, w ≠ 0 ∧ 2 * spread q w ≤ ‖w‖ * diameter q

theorem tiny (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Four, On (range γ) q ∧ diameter q < δ ∧ Wide q ∧
      ∃ β η : ℝ, Fits γ β η q ∧ Target q := by
  obtain ⟨m,hm,sm⟩ := D.calibrated.small hd
  obtain ⟨η,he,hs⟩ := exists_between (lt_min hm (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨im,lim⟩ := lt_min_iff.mp hs
  obtain ⟨ε,ep,_,k⟩ := Trapezoid.crossing D hn he lim
  obtain ⟨β,hb,hβ⟩ := exists_between ep
  obtain ⟨S,_,_,f,_,q,hq,t⟩ := k β ⟨hb,hβ⟩
  have h := f q hq
  refine ⟨q,?_,?_,wide h t,β,η,h,t⟩
  · obtain ⟨a,b,d,c,u,v,w,l,_,rfl⟩ := Trapezoid.ordered h
    exact ⟨mem_range_self _,mem_range_self _,mem_range_self _,mem_range_self _,h.distinct,
      D.inj a d (u.trans v) (by linarith),D.inj b c (v.trans w) (by linarith)⟩
  · obtain ⟨a,b,d,c,u,v,w,l,_,rfl⟩ := Trapezoid.ordered h
    have small (x y : ℝ) (xy : x < y) (len : y-x ≤ η) : ‖γ y - γ x‖ < δ := by
      rw [← dist_eq_norm,dist_comm]
      exact sm (x,y) ⟨sub_pos.mpr xy,len.trans_lt im⟩
    simp only [diameter,firstDiag,secondDiag,outer,Trapezoid.inner,max_lt_iff]
    exact ⟨⟨small a d (u.trans v) (by linarith),small b c (v.trans w) (by linarith)⟩,
      ⟨small a c (u.trans (v.trans w)) l,small b d v (by linarith)⟩,
      small a b u (by linarith),small d c w (by linarith)⟩

private theorem inside {p : ℂ} {r : ℝ} {G : Set ℂ}
    (h : On G q) (small : diameter q < r/2) (first : q.1.1 ∈ ball p (r/2)) :
    On (G ∩ ball p r) q := by
  have near (x : ℂ) (hx : ‖x - q.1.1‖ < r/2) : x ∈ ball p r := by
    rw [← dist_eq_norm] at hx
    rw [mem_ball] at first ⊢
    linarith only [dist_triangle x q.1.1 p,hx,first]
  simp only [diameter,max_lt_iff] at small
  obtain ⟨a,b,d,c,rest⟩ := h
  exact ⟨⟨a,ball_subset_ball (half_le_self (by
    have k := (norm_nonneg _).trans_lt small.1.1
    linarith)) first⟩,⟨b,near _ small.2.2.1⟩,⟨d,near _ small.1.1⟩,
    ⟨c,near _ small.2.1.1⟩,rest⟩

theorem site (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ p ∈ range γ, ∀ r > (0:ℝ), ∃ q : Four, On (range γ ∩ ball p r) q ∧
      Wide q ∧ ∃ β η : ℝ, Fits γ β η q ∧ Target q := by
  classical
  by_contra! no
  choose r hr stop using fun x : ℝ => no (γ x) (mem_range_self x)
  let U (x : ℝ) := γ ⁻¹' ball (γ x) (r x/2)
  have op (x : ℝ) : IsOpen (U x) := isOpen_ball.preimage D.cont
  have cov : Icc (0:ℝ) 1 ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (hr x))⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U op cov
  obtain ⟨δ,hδ,limit⟩ := TipLocalization.lower F (fun x => r x/2) (fun x => half_pos (hr x))
  obtain ⟨q,hq,d,w,β,η,h,t⟩ := tiny D hn hδ
  obtain ⟨a,ea⟩ := hq.1
  obtain ⟨x,xF⟩ := mem_iUnion.mp (hF (show Int.fract a ∈ Icc (0:ℝ) 1 from
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩))
  obtain ⟨xf,hx⟩ := mem_iUnion.mp xF
  have first : q.1.1 ∈ ball (γ x) (r x/2) := by
    change γ (Int.fract a) ∈ ball (γ x) (r x/2) at hx
    rwa [Int.fract,D.calibrated.int_period,ea] at hx
  exact stop x q (inside hq (d.trans_le (limit x xf)) first) w β η h t

theorem square_circle {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (h : ∀ p ∈ range Γ, Local (range Γ) p) : HasCenteredSquare (range Γ) := by
  obtain ⟨g,e,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  rw [← e] at h ⊢
  by_contra hn
  obtain ⟨p,hp,k⟩ := site D hn
  obtain ⟨r,hr,small⟩ := h p hp
  obtain ⟨q,onq,w,_⟩ := k r hr
  obtain ⟨v,hv,b⟩ := small q onq
  exact (w v hv).not_le b

end SquarePeg.WidthSquare
end
