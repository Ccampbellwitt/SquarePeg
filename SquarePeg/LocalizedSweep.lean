import SquarePeg.SweepPatch
import SquarePeg.SweepForcing
import SquarePeg.DemandLevels
import SquarePeg.SweepExits

/-!
# Stationary collapse with two simultaneous requests

A single parameter works in every neighborhood and for every
sufficiently small band of physical side lengths. Within that band a
single compact connected family responds to all continuous choices
of direction and size, even choices depending on the vertices.
-/

noncomputable section
namespace SquarePeg.LocalizedSweep
open Set Real Exchange ChartBundle InvariantFour TipLocalization
  LongSweep ForceComponent DemandLevels SweepPatch
open scoped unitInterval

variable {γ : ℝ → ℂ} {t r : ℝ}

def Family (D : ChartData γ) (t r m M : ℝ) : Prop :=
  ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧
    (∀ q ∈ S, Allowed D q ∧ Patch γ t r q) ∧ Forces S (Demand D m M)

def Site (D : ChartData γ) (t : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∃ M > (0:ℝ), ∀ m ∈ Ioo (0:ℝ) M, Family D t r m M

theorem site (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ t : ℝ, Site D t := by
  classical
  by_contra bad
  unfold Site at bad
  push_neg at bad
  choose r hr stop using bad
  choose U ho ht e he localize using fun t => SweepPatch.patch D t (hr t)
  have cov : Icc (0:ℝ) 1 ⊆ ⋃ t, U t := fun x _ => mem_iUnion.mpr ⟨x,ht x⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U ho cov
  obtain ⟨η,hη,limit⟩ := TipLocalization.lower F e he
  obtain ⟨M,hM,band⟩ := SweepForcing.short D hn hη
  choose m hm block using fun i => stop i M hM
  obtain ⟨ε,hε,uniform⟩ := TipLocalization.lower F m (fun i => (hm i).1)
  have small : min ε (M/2) ∈ Ioo (0:ℝ) M :=
    ⟨lt_min hε (half_pos hM),(min_le_right _ _).trans_lt (half_lt_self hM)⟩
  obtain ⟨K,ck,loc,h⟩ := band _ small
  obtain ⟨S,sk,cs,ks,fs⟩ := connected D ck (fun q hq => (loc q hq).1) h
  obtain ⟨q,hq⟩ := ks.nonempty
  obtain ⟨a,b,d,c,_,_,_,_,_,eq⟩ := (loc q (sk hq)).2
  obtain ⟨t,ht'⟩ := mem_iUnion.mp
    (hF (show Int.fract b ∈ Icc (0:ℝ) 1 from
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩))
  obtain ⟨tF,hx⟩ := mem_iUnion.mp ht'
  have onU : q.1.2 ∈ γ '' U t :=
    ⟨Int.fract b,hx,by rw [Int.fract,D.calibrated.int_period,eq]⟩
  have sub := localize t S ks (fun p hp =>
    ⟨(loc p (sk hp)).1,arc_mono (limit t tF) (loc p (sk hp)).2⟩) ⟨q,hq,onU⟩
  exact block t ⟨S,cs,ks,fun p hp => ⟨(loc p (sk hp)).1,sub p hp⟩,
    shrink fs small.2 ⟨(min_le_left _ _).trans (uniform t tF),(hm t).2.le⟩⟩

theorem square_or_site {Γ : Circle → ℂ} (hc : Continuous Γ)
    (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
      ∃ γ : ℝ → ℂ, range γ = range Γ ∧ ∃ D : ChartData γ, ∃ t, Site D t := by
  by_cases h : HasCenteredSquare (range Γ)
  · exact Or.inl h
  obtain ⟨g,e,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  exact Or.inr ⟨g,e,D,site D (by rwa [e])⟩


/-- On each sufficiently small exact physical level, a single continuum
still answers every continuous direction request. -/
theorem levels {D : ChartData γ} (h : Site D t) (hr : 0 < r) :
    ∃ M > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) M, ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧
      (∀ q ∈ S, Allowed D q ∧ Patch γ t r q ∧ PhysicalLevel.side q = s) ∧
      ∀ f : Four → I, Continuous f → ∃ q ∈ S, Shape D q (f q) := by
  obtain ⟨M,hM,band⟩ := h r hr
  refine ⟨M,hM,?_⟩
  intro s hs
  have small : s/2 < M := (half_lt_self hs.1).trans_le hs.2
  obtain ⟨K,ck,_,ok,hk⟩ := band (s/2) ⟨half_pos hs.1,small⟩
  obtain ⟨S,sk,cs,ks,size,all⟩ := fixed D ck (fun p hp => (ok p hp).1) hk
    (show s ∈ Icc (s/2) M from ⟨(half_lt_self hs.1).le,hs.2⟩)
  exact ⟨S,cs,ks,fun p hp => ⟨(ok p (sk hp)).1,(ok p (sk hp)).2,size p hp⟩,all⟩

theorem stationary (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (h : Site D t) : RectangleLocation.Stationary D t := by
  intro r hr
  obtain ⟨M,hM,band⟩ := h r hr
  refine ⟨M,hM,?_⟩
  intro ε hε
  obtain ⟨m,hm,h'⟩ := exists_between (lt_min hM hε)
  obtain ⟨K,ck,_,ok,hk⟩ := band m ⟨hm,(lt_min_iff.mp h').1⟩
  obtain ⟨S,sk,cs,ks,shape,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ :=
    slice D ck (fun p hp => (ok p hp).1) hk (f := fun _ => PrincipalSweep.mid) continuous_const
  have rect := fun z hz => SweepExits.rectangle D hn (ok z (sk hz)).1 (shape z hz)
  refine ⟨S,cs,ks,?_,fun z hz => (rect z hz).2.2,
    ⟨p,hp,ep.trans_lt (lt_min_iff.mp h').2⟩,q,hq,eq.ge⟩
  intro z hz
  obtain ⟨⟨_,hm',_⟩,a,b,d,c,ha,hc,ab,bd,dc,ca,ez⟩ := ok z (sk hz)
  have hl := (rect z hz).2.1
  subst z
  refine ⟨a,b,d,c,ha,hc,⟨ab,bd,dc,ca,?_,hl⟩,rfl⟩
  unfold TurnLabels.Midpoint at hm'
  dsimp only at hm'
  linear_combination hm'

end SquarePeg.LocalizedSweep
end
