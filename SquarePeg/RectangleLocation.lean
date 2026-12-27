import SquarePeg.InteriorContacts
import SquarePeg.InteriorTurn
import SquarePeg.TipLocalization

/-!
# Interior contacts localize shrinking ordered rectangles

Each interior disk contact cuts off the second vertex of sufficiently
short rectangles whose lifted turn there is a positive quarter. A finite
cover by intervals between contacts localizes a connected family without
a path or a regularity assumption on the original curve.
-/

noncomputable section
namespace SquarePeg.RectangleLocation
open Set Real Exchange ChartBundle InvariantFour TurnLabels TipPatch
  ShortRectangles TipLocalization

variable {γ : ℝ → ℂ} {S : Set Four} {t r x η : ℝ}

theorem relift_second (D : ChartData γ) {q : Four} (h : Short γ η q) (e : γ x = q.1.2) :
    ∃ a d c, OnArc γ a x d c ∧ c-a < η ∧ q = ((γ a,γ x),(γ d,γ c)) := by
  obtain ⟨a,b,d,c,⟨ab,bd,dc,ca,hm,hl⟩,hs,rfl⟩ := h
  obtain ⟨n,hn⟩ := RhoAlphaConstruction.exists_int_sub_of_apply_eq
    D.cont D.periodic D.inj (show γ b = γ x from e.symm)
  subst x
  refine ⟨a+n,d+n,c+n,⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩,
    by linarith,?_⟩
  · simpa only [D.periodic_int] using hm
  · simpa only [D.periodic_int] using hl
  · simp only [D.periodic_int]

def Miss (D : ChartData γ) (x η : ℝ) : Prop :=
  ∀ q : Four, 1/4 ≤ turn D q → Short γ η q → γ x ≠ q.1.2

theorem dense_miss (D : ChartData γ) {l h : ℝ} (hl : l < h) :
    ∃ x ∈ Ioo l h, ∃ η > (0:ℝ), Miss D x η := by
  obtain ⟨x,hx,ball⟩ := InteriorContacts.dense D hl
  obtain ⟨e,he,cut⟩ := InteriorTurn.cut D ball
  refine ⟨x,hx,e,he,?_⟩
  intro q hq h eq
  obtain ⟨a,d,c,arc,sz,rfl⟩ := relift_second D h eq
  have ab := arc.1
  have bd := arc.2.1
  have dc := arc.2.2.1
  exact (not_le.mpr (cut a d (by linarith) ab bd (by linarith) (γ c))) hq

private theorem mono {e : ℝ} (h : η ≤ e) {q : Four} (hq : Short γ η q) :
    Short γ e q := by
  obtain ⟨a,b,d,c,ha,hc,eq⟩ := hq
  exact ⟨a,b,d,c,ha,hc.trans_le h,eq⟩

/-- The two contact parameters may be chosen before the family. -/
theorem patch (D : ChartData γ) (t : ℝ) (hr : 0 < r) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∃ η > (0:ℝ),
      ∀ S : Set Four, IsConnected S →
      (∀ q ∈ S, 1/4 ≤ turn D q ∧ Short γ η q) →
      (∃ q ∈ S, q.1.2 ∈ γ '' U) → S ⊆ Rects γ t r := by
  obtain ⟨l,hl,e,he,el⟩ := dense_miss D (show t-r/2 < t by linarith)
  obtain ⟨h,hh,d,hd,dh⟩ := dense_miss D (show t < t+r/2 by linarith)
  let η := min (min e d) (r/2)
  have e₀ : η ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have d₀ : η ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have r₀ : η ≤ r/2 := min_le_right _ _
  refine ⟨Ioo l h,isOpen_Ioo,⟨hl.2,hh.1⟩,η,lt_min (lt_min he hd) (half_pos hr),?_⟩
  rintro S ks hs ⟨q,hq,x,hx,eq⟩
  have cf : Continuous (fun p : Four => p.1.2) := continuous_snd.comp continuous_fst
  have onCurve : ∀ p ∈ S, p.1.2 ∈ range γ := by
    intro p hp
    obtain ⟨a,b,u,c,_,_,ep⟩ := (hs p hp).2
    exact ⟨b,by rw [ep]⟩
  have miss : ∀ p ∈ S, ∀ y ∈ Icc l h, γ y = p.1.2 → y ∈ Ioo l h := by
    intro p hp y hy ey
    obtain ⟨h₁,h₂⟩ := hs p hp
    exact ⟨hy.1.lt_of_ne (fun E => el p h₁ (mono e₀ h₂) ((congrArg γ E).trans ey)),
      hy.2.lt_of_ne (fun E => dh p h₁ (mono d₀ h₂) ((congrArg γ E.symm).trans ey))⟩
  have sub := capture_by_vertex D ks cf onCurve miss hq (Ioo_subset_Icc_self hx) eq
  intro p hp
  obtain ⟨b,hb,eb⟩ := sub hp
  obtain ⟨a,u,c,arc,sz,ep⟩ := relift_second D (hs p hp).2 eb
  have bc := arc.2.1.trans arc.2.2.1
  exact ⟨a,b,u,c,by linarith only [sz,bc,r₀,hl.1,hb.1],
    by linarith only [sz,arc.1,r₀,hh.2,hb.2],arc,ep⟩

/-- Attain arbitrarily small and uniformly positive sizes on one
connected set in the indicated neighborhood. -/
def Span (D : ChartData γ) (t r δ ε : ℝ) : Prop :=
  ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧ S ⊆ Rects γ t r ∧
    (∀ q ∈ S, Quarters D q) ∧ (∃ q ∈ S, PhysicalLevel.side q < ε) ∧
    (∃ q ∈ S, δ ≤ PhysicalLevel.side q)

/-- The same point works for every neighborhood. The size threshold
may depend on the neighborhood and the family may depend on ε. -/
def Stationary (D : ChartData γ) (t : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), Span D t r δ ε

theorem stationary (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ t : ℝ, Stationary D t := by
  classical
  by_contra bad
  unfold Stationary at bad
  push_neg at bad
  choose r hr stop using bad
  choose U ho ht e he localize using fun t => patch D t (hr t)
  have cov : Icc (0:ℝ) 1 ⊆ ⋃ t, U t := fun x _ => mem_iUnion.mpr ⟨x,ht x⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U ho cov
  obtain ⟨η,hη,limit⟩ := lower F e he
  obtain ⟨δ,hδ,span⟩ := ShortRectangleFamily.principal D hn hη
  choose m hm block using fun i => stop i δ hδ
  obtain ⟨ε,hε,uniform⟩ := lower F m hm
  obtain ⟨S,cs,ks,loc,⟨q,hq,small⟩,big⟩ := span ε hε
  obtain ⟨a,b,d,c,_,_,eq⟩ := (loc q hq).2
  obtain ⟨t,ht'⟩ := mem_iUnion.mp
    (hF (show Int.fract b ∈ Icc (0:ℝ) 1 from
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩))
  obtain ⟨tF,hx⟩ := mem_iUnion.mp ht'
  have onU : q.1.2 ∈ γ '' U t :=
    ⟨Int.fract b,hx,by rw [Int.fract,D.calibrated.int_period,eq]⟩
  have sub := localize t S ks (fun p hp =>
    ⟨(loc p hp).1.1.ge,mono (limit t tF) (loc p hp).2⟩) ⟨q,hq,onU⟩
  exact block t ⟨S,cs,ks,sub,fun p hp => (loc p hp).1,
    ⟨q,hq,small.trans_le (uniform t tF)⟩,big⟩

theorem no_barrier {D : ChartData γ} (h : Stationary D t) (hr : 0 < r) :
    ¬ Barrier γ t r := by
  intro h'
  obtain ⟨δ,hδ,spans⟩ := h r hr
  obtain ⟨ε,hε,bound⟩ := h' δ hδ
  obtain ⟨S,_,ks,sub,_,⟨q,hq,hsmall⟩,hbig⟩ := spans ε hε
  exact (not_le.mpr hsmall) (bound S sub ks hbig q hq)

/-- Every sufficiently small prescribed long side occurs locally,
with all four signed turns fixed. -/
theorem exact_sizes {D : ChartData γ} (h : Stationary D t) (hr : 0 < r) :
    ∃ δ > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) δ, ∃ q ∈ Rects γ t r,
      Quarters D q ∧ PhysicalLevel.side q = s := by
  obtain ⟨δ,hδ,spans⟩ := h r hr
  refine ⟨δ,hδ,?_⟩
  intro s hs
  obtain ⟨S,_,ks,sub,turns,⟨p,hp,hsmall⟩,⟨q,hq,hbig⟩⟩ := spans s hs.1
  have cs : Continuous PhysicalLevel.side := by unfold PhysicalLevel.side; fun_prop
  obtain ⟨z,hz,ez⟩ := ks.isPreconnected.intermediate_value hp hq cs.continuousOn
    (show s ∈ Icc _ _ from ⟨hsmall.le,hs.2.trans hbig⟩)
  exact ⟨z,sub hz,turns z hz,ez⟩

theorem square_or_stationary {Γ : Circle → ℂ} (hc : Continuous Γ)
    (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
      ∃ γ : ℝ → ℂ, range γ = range Γ ∧ ∃ D : ChartData γ, ∃ t, Stationary D t := by
  by_cases h : HasCenteredSquare (range Γ)
  · exact Or.inl h
  obtain ⟨g,e,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  exact Or.inr ⟨g,e,D,stationary D (by rwa [e])⟩

end SquarePeg.RectangleLocation
end
