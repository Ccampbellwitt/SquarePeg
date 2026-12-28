import SquarePeg.PairedDepthsChartFaces
import SquarePeg.PairedDepthsSpan

/-! # A common positive passage for all valid cuts at a fixed scale -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftChart
open Lattice Set

variable {f g F G : ℝ → ℝ} {T : ℝ} {P : ShiftChart}

/-- Minimize over physical outer marks, so the compact set does not depend
on the smoothing parameter. In particular, either mark can be negative. -/
theorem passage_small (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T)
    {η : ℝ} (hpη : 0 < η) :
    ∃ b d : ℝ, b < η ∧ 0 < d ∧ ∀ P : ShiftChart, P.Valid T → Passage (P.action F G T) b d := by
  have dt : 0 < 2*T := by positivity
  have tu : T ≤ 3*T := by linarith
  obtain ⟨m,mp,lb⟩ := short_floor hf hg cf cg e j tp tu
  obtain ⟨b,bp,bl⟩ := exists_between (lt_min (lt_min zero_lt_one hpη) (div_pos mp dt))
  let h := 2*T*b
  have hp : 0 < h := mul_pos dt bp
  have hm : h < m := by
    rw [show h = b*(2*T) by unfold h; ring]
    exact (lt_div_iff₀ dt).mp (bl.trans_le (min_le_right _ _))
  let K : Set (ℝ × ℝ) := (Icc (-6*T) (3*T) ×ˢ Icc (-6*T) (3*T)) ∩
    {p | T ≤ max p.1 p.2}
  have kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.max continuous_snd))
  have a : T ∈ Icc (-6*T) (3*T) := ⟨by linarith,tu⟩
  have ne : K.Nonempty := ⟨(T,T),⟨a,a⟩,le_max_left T T⟩
  let W := fun p : ℝ × ℝ => jointMass F G p.1 p.2 h + ((p.2-p.1)^2-h^2)/2
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun z => (j z).continuousAt
  have cw : Continuous W := by unfold W jointMass; fun_prop
  obtain ⟨p,pk,least⟩ := kc.exists_isMinOn ne cw.continuousOn
  have wp : 0 < W p := by
    by_contra! w
    apply not_le.mpr hm
    apply lb p.1 p.2 h ⟨pk.2,max_le pk.1.1.2 pk.1.2.2⟩ hp
    unfold W at w
    linarith only [w]
  obtain ⟨d,dp,dl⟩ := exists_between (lt_min wp (show 0 < 16*T^2 by positivity))
  obtain ⟨lo,hi⟩ := lt_min_iff.mp (bl.trans_le (min_le_left _ _))
  refine ⟨b,d,hi,dp,?_⟩
  intro P v
  refine ⟨bp,lo,fun x hx edge =>
    (dl.trans_le (min_le_right _ _)).trans_le (uniform_ends hf hg e j v hx edge),?_⟩
  intro x hx top rail
  have lo := (between v x).2
  rw [top,mul_one] at lo
  have hi : max (P.left T x) (P.right T x) ≤ 3*T := (bounds v hx).1
  have diff := diff P T x
  have k : (P.left T x,P.right T x) ∈ K := by
    unfold terrainShift at diff
    have l := mul_nonneg tp.le (hx 2).1
    have r := mul_le_of_le_one_right tp.le (hx 2).2
    obtain ⟨u,v⟩ := max_le_iff.mp hi
    refine ⟨⟨⟨?_,u⟩,⟨?_,v⟩⟩,lo⟩
    all_goals
      rcases le_max_iff.mp lo with t|t <;> dsimp only <;> linarith only [tp,l,r,diff,t]
  have q := (dl.trans_le (min_le_left _ _)).trans_le (least k)
  change d < jointMass F G (P.left T x) (P.right T x) h +
      ((P.right T x - P.left T x)^2-h^2)/2 at q
  rw [diff] at q
  simpa only [action,terrainH,rail,h] using q

theorem passage (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) :
    ∃ b d : ℝ, 0 < d ∧ ∀ P : ShiftChart, P.Valid T → Passage (P.action F G T) b d := by
  obtain ⟨b,d,_,dp,h⟩ := passage_small hf hg cf cg e j tp zero_lt_one
  exact ⟨b,d,dp,h⟩

theorem rail (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (v : P.Valid T) :
    ∀ η : ℝ, 0 < η → ∃ b ∈ Ioo 0 (min η 1), Rail (P.action F G T) b := by
  intro η p
  obtain ⟨b,d,l,dp,h⟩ := passage_small hf hg cf cg e j v.pos p
  exact ⟨b,⟨(h P v).low,lt_min l (h P v).high⟩,fun x hx a c =>
    dp.trans ((h P v).rail x hx a c)⟩

end SquarePeg.ArcReturn.PairedDepths.ShiftChart
end
