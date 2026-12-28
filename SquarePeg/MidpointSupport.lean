import SquarePeg.MidpointMargin

/-! # Supporting inequalities at the best protected configurations

A tilted linear residual is exact at the optimizer. Decreasing its
coefficient, even infinitesimally, is impossible anywhere above the
same projection threshold unless the maximizer was already a square.
-/

noncomputable section
namespace SquarePeg.MidpointMargin
open Set ChartBundle InvariantFour BalancedContinuum BalancedCoverage
  MovingDefect Trapezoid Exchange
variable {G : Set ℂ} {q : Four} {b : ℝ}

def beam (e : ℂ) (q : Four) : ℝ := (K q / e).re

theorem beam_le {e : ℂ} (h : ‖e‖ = 1) (x : Four) : beam e x ≤ ‖K x‖ := by
  simpa only [beam,norm_div,h,div_one] using Complex.re_le_norm (K x / e)

theorem beam_at {z : ℂ} (n : z ≠ 0) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ (z / e).re = ‖z‖ := by
  have p := norm_pos_iff.mpr n
  have w : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  refine ⟨z / ‖z‖,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self p.ne']
  · rw [show z / (z / ↑‖z‖) = (‖z‖ : ℂ) by field_simp,Complex.ofReal_re]

def Attains (G : Set ℂ) (e : ℂ) (a : ℝ) (k : ℂ) (p : Four) : Prop :=
  p ∈ pairs G ∧ a < beam e p ∧ defect p = k * ((beam e p - a : ℝ) : ℂ)

structure Support (G : Set ℂ) (b : ℝ) (p : Four) (e k : ℂ) : Prop where
  max : IsMaxOn (score b) (pairs G) p
  pos : 0 < score b p
  sep : Separated p (score b p)
  unit : ‖e‖ = 1
  aligned : beam e p = ‖K p‖
  touch : Attains G e (score b p) k p
  size : b * ‖k‖ = 1
  exclusion : ∀ l : ℂ, b * ‖l‖ < 1 → ∀ x : Four, ¬ Attains G e (score b p) l x

theorem smaller_impossible {a : ℝ} {e l : ℂ} (he : ‖e‖ = 1)
    (bound : ∀ x ∈ pairs G, score b x ≤ a)
    (hl : b * ‖l‖ < 1) (x : Four) (hit : Attains G e a l x) : False := by
  obtain ⟨hx,px,ex⟩ := hit
  have r := bound x hx
  have g := sub_pos.mpr px
  unfold score at r
  rw [ex,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos g,← mul_assoc] at r
  linarith only [r,beam_le he x,mul_lt_mul_of_pos_right hl g]

theorem supporting (cg : IsCompact G) (hn : ¬ HasCenteredSquare G)
    (hb : 1 ≤ b) (start : ∃ x ∈ pairs G, 0 < score b x) :
    ∃ p : Four, ∃ e k : ℂ, Support G b p e k := by
  obtain ⟨x,hx,px⟩ := start
  obtain ⟨p,hp,high⟩ := (compact_pairs cg).exists_isMaxOn ⟨x,hx⟩
    (continuous_score b).continuousOn
  have pp := px.trans_le (high hx)
  have nz : defect p ≠ 0 := fun z => hn (finish hp pp hb z)
  have bp : 0 < b := zero_lt_one.trans_le hb
  have m := mul_pos bp (norm_pos_iff.mpr nz)
  have kp : 0 < ‖K p‖ := by unfold score at pp; linarith only [pp,m]
  obtain ⟨e,he,eq⟩ := beam_at (norm_pos_iff.mp kp)
  change beam e p = ‖K p‖ at eq
  let d := beam e p - score b p
  have de : d = b * ‖defect p‖ := by unfold d score; rw [eq]; ring
  have dp : 0 < d := de.symm ▸ m
  let k := defect p / (d : ℂ)
  have touch : Attains G e (score b p) k p :=
    ⟨hp,sub_pos.mp dp,(div_mul_cancel₀ (defect p) (Complex.ofReal_ne_zero.mpr dp.ne')).symm⟩
  have sz : b * ‖k‖ = 1 := by
    unfold k
    rw [norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos dp,← mul_div_assoc,← de,div_self dp.ne']
  exact ⟨p,e,k,high,pp,separation hp hb,he,eq,touch,sz,
    fun _ sm _ => smaller_impossible he (fun _ h => high h) sm _⟩

theorem circle_support {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (hn : ¬ HasCenteredSquare (range Γ)) :
    ∃ p : Four, ∃ e k : ℂ, Support (range Γ) 1 p e k := by
  apply supporting (isCompact_range hc) hn le_rfl
  obtain ⟨g,h,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  rw [← h] at hn ⊢
  exact seed D hn

end SquarePeg.MidpointMargin
end
