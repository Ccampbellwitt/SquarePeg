import SquarePeg.MidpointSupport

/-! # Exact extremal slope for each prescribed positive separation

The height a is prescribed first. The only compact set used in the
division step consists of configurations whose six distances are
already at least a/2.
-/

noncomputable section
namespace SquarePeg.MidpointMargin
open Set ChartBundle InvariantFour BalancedContinuum Trapezoid Exchange
variable {G : Set ℂ} {a b c : ℝ} {p : Four}

def band (G : Set ℂ) (a : ℝ) := {p ∈ pairs G | a ≤ score 1 p}

theorem compact_band (cg : IsCompact G) (a : ℝ) : IsCompact (band G a) :=
  (compact_pairs cg).inter_right (isClosed_le continuous_const (continuous_score 1))

theorem nonzero_on_band (hn : ¬ HasCenteredSquare G) (pa : 0 < a)
    (hp : p ∈ band G a) : 0 < ‖defect p‖ :=
  norm_pos_iff.mpr (fun h => hn (finish hp.1 (pa.trans_le hp.2) le_rfl h))

def Best (G : Set ℂ) (a b : ℝ) : Prop :=
  1 < b ∧ (∃ p ∈ pairs G, score b p = a) ∧ (∀ x ∈ pairs G, score b x ≤ a)

theorem best_at (cg : IsCompact G) (hn : ¬ HasCenteredSquare G)
    (pa : 0 < a) (start : ∃ q ∈ pairs G, a < score 1 q) :
    ∃ b : ℝ, Best G a b := by
  obtain ⟨q,hq,sq⟩ := start
  let cost (p : Four) := (‖K p‖ - a) / ‖defect p‖
  have ok (p : Four) (hp : p ∈ band G a) := nonzero_on_band hn pa hp
  have ck : Continuous K := by unfold K firstDiag secondDiag; fun_prop
  have cont : ContinuousOn cost (band G a) :=
    (ck.norm.sub continuous_const).continuousOn.div continuous_defect.norm.continuousOn
      (fun p hp => (ok p hp).ne')
  have hq' : q ∈ band G a := ⟨hq,sq.le⟩
  obtain ⟨p,hp,mx⟩ := (compact_band cg a).exists_isMaxOn ⟨q,hq'⟩ cont
  have l : 1 < cost q := by
    apply (lt_div_iff₀ (ok q hq')).mpr
    unfold score at sq
    linarith only [sq]
  have mid : 1 < cost p := l.trans_le (mx hq')
  refine ⟨cost p,mid,⟨p,hp.1,?_⟩,?_⟩
  · unfold score cost
    rw [div_mul_cancel₀ _ (ok p hp).ne']
    ring
  intro x hx
  by_cases he : a ≤ score 1 x
  · have m : cost x ≤ cost p := mx (show x ∈ band G a from ⟨hx,he⟩)
    have t := (div_le_iff₀ (ok x ⟨hx,he⟩)).mp m
    unfold score
    linarith only [t]
  · unfold score at he ⊢
    linarith only [not_le.mp he,mul_le_mul_of_nonneg_right mid.le (norm_nonneg (defect x))]

theorem best_strict {a' : ℝ} (hn : ¬ HasCenteredSquare G)
    (pa : 0 < a) (pa' : 0 < a') (s : Best G a b) (t : Best G a' c) :
    a < a' ↔ c < b := by
  obtain ⟨p,hp,e⟩ := s.2.1
  obtain ⟨q,hq,f⟩ := t.2.1
  have fp : 0 < ‖defect p‖ :=
    norm_pos_iff.mpr (fun z => hn (finish hp (pa.trans_eq e.symm) s.1.le z))
  have fq : 0 < ‖defect q‖ :=
    norm_pos_iff.mpr (fun z => hn (finish hq (pa'.trans_eq f.symm) t.1.le z))
  constructor
  · intro d
    have lim := s.2.2 q hq
    unfold score at lim f
    apply lt_of_not_ge
    intro h
    linarith only [d,f,lim,mul_le_mul_of_nonneg_right h fq.le]
  · intro d
    have lim := t.2.2 p hp
    unfold score at lim e
    linarith only [e,lim,mul_lt_mul_of_pos_right d fp]

theorem family {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (hn : ¬ HasCenteredSquare (range Γ)) :
    ∃ r > (0 : ℝ), ∀ a ∈ Ioo (0:ℝ) r, ∃ b : ℝ, Best (range Γ) a b ∧
      ∃ p : Four, ∃ e k : ℂ, Support (range Γ) b p e k ∧ score b p = a := by
  obtain ⟨q,u,v,top⟩ := circle_support hc hi hn
  refine ⟨score 1 q,top.pos,?_⟩
  intro a ha
  obtain ⟨b,best⟩ := best_at (isCompact_range hc) hn ha.1 ⟨q,top.touch.1,ha.2⟩
  obtain ⟨x,hx,eq⟩ := best.2.1
  obtain ⟨p,e,k,w⟩ := supporting (isCompact_range hc) hn best.1.le
    ⟨x,hx,ha.1.trans_eq eq.symm⟩
  exact ⟨b,best,p,e,k,w,le_antisymm (best.2.2 p w.touch.1) (eq.symm.trans_le (w.max hx))⟩

end SquarePeg.MidpointMargin
end
