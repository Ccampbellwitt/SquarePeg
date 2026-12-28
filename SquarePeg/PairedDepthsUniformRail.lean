import SquarePeg.PairedDepthsTerrainAction
import SquarePeg.PairedDepthsSpan

/-! # A rail and a positive action floor independent of the smoothing parameter -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Lattice Set

variable {f g F G : ℝ → ℝ} {T ε : ℝ}

/-- The end faces have shift of magnitude 6T and retreat at most 2T. -/
private theorem uniform_ends (hf : InCone f) (hg : InCone g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) (x : Vec) (hx : x ∈ domain)
    (edge : x 2 = 0 ∨ x 2 = 1) : 16*T^2 ≤ terrainU F G T ε x := by
  obtain ⟨_,hn,hh⟩ := terrain_bounds ep et hx
  have mf := monotone_of_hasDerivAt_nonneg (f' := f) e (nonnegative_height hf)
  have mg := monotone_of_hasDerivAt_nonneg (f' := g) j (nonnegative_height hg)
  unfold terrainU jointMass
  apply le_add_of_nonneg_of_le
  · exact add_nonneg (sub_nonneg.mpr (mf (sub_le_self _ hn)))
      (sub_nonneg.mpr (mg (sub_le_self _ hn)))
  have sq := pow_le_pow_left₀ hn hh 2
  unfold terrainShift
  rcases edge with u|u <;> rw [u] <;> linarith only [sq]

/-- Minimize over physical outer marks, so the compact set does not depend
on the smoothing parameter. In particular, either mark can be negative. -/
theorem terrain_passage (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) :
    ∃ b d : ℝ, 0 < d ∧ ∀ ε ∈ Ioo 0 T, Passage (terrainU F G T ε) b d := by
  have dt : 0 < 2*T := by positivity
  have tu : T ≤ 2*T := by linarith
  obtain ⟨m,mp,lb⟩ := short_floor hf hg cf cg e j tp tu
  obtain ⟨b,bp,bl⟩ := exists_between (lt_min zero_lt_one (div_pos mp dt))
  let h := 2*T*b
  have hp : 0 < h := mul_pos dt bp
  have hm : h < m := by
    rw [show h = b*(2*T) by unfold h; ring]
    exact (lt_div_iff₀ dt).mp (bl.trans_le (min_le_right _ _))
  let K : Set (ℝ × ℝ) := (Icc (-6*T) (2*T) ×ˢ Icc (-6*T) (2*T)) ∩
    {p | T ≤ max p.1 p.2}
  have kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.max continuous_snd))
  have a : T ∈ Icc (-6*T) (2*T) := ⟨by linarith,tu⟩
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
  refine ⟨b,d,dp,?_⟩
  intro ε he
  obtain ⟨ep,et⟩ := he
  refine ⟨bp,bl.trans_le (min_le_left _ _),fun x hx edge =>
    (dl.trans_le (min_le_right _ _)).trans_le (uniform_ends hf hg e j ep et x hx edge),?_⟩
  intro x hx top rail
  have lo := (smooth_cut ep (terrain_top T ε x)).1
  rw [top,mul_one] at lo
  have hi : max (terrainS T ε x) (terrainT T ε x) ≤ 2*T :=
    (terrain_bounds ep et hx).1.trans (by linarith)
  have diff := terrain_diff T ε x
  have k : (terrainS T ε x,terrainT T ε x) ∈ K := by
    unfold terrainShift at diff
    have l := mul_nonneg tp.le (hx 2).1
    have r := mul_le_of_le_one_right tp.le (hx 2).2
    obtain ⟨u,v⟩ := max_le_iff.mp hi
    refine ⟨⟨⟨?_,u⟩,⟨?_,v⟩⟩,lo⟩
    all_goals
      rcases le_max_iff.mp lo with t|t <;> dsimp only <;> linarith only [tp,l,r,diff,t]
  have q := (dl.trans_le (min_le_left _ _)).trans_le (least k)
  change d < jointMass F G (terrainS T ε x) (terrainT T ε x) h +
      ((terrainT T ε x - terrainS T ε x)^2-h^2)/2 at q
  rw [terrain_diff] at q
  simpa only [terrainU,terrainH,rail,h] using q

end SquarePeg.ArcReturn.PairedDepths
end
