import SquarePeg.PairedDepthsSmoothTrace
import SquarePeg.PairedDepthsClosedLimit
import SquarePeg.PairedDepthsUniformRail

/-!
# Exact action and the maximum-depth switch on one continuum

For a fixed positive cutoff, a single compact band works for all the
indicated action requests. A new continuum may be needed for each
request. The upper endpoint is a depth constraint and the other
endpoint is an equality of actions. They can coincide.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Lattice Set

structure ActionTrace (f g F G : ℝ → ℝ) (a T : ℝ) (R : DepthTriple → ℝ)
    (C : Set DepthTriple) : Prop where
  compact : IsCompact C
  connected : IsConnected C
  band : C ⊆ innerBand f g a T
  level : ∀ p ∈ C, CommonLevel f g (cutoff p) p
  positive : ∀ p ∈ C, 0 < outerGap f g p
  above : ∀ p ∈ C, R p ≤ depthAction F G p
  exact_hit : ∃ p ∈ C, depthAction F G p = R p
  top : ∃ p ∈ C, cutoff p = T

variable {f g F G : ℝ → ℝ} {R : DepthTriple → ℝ} {a b c T L : ℝ}

theorem action_trace_limit (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ap : 0 < a) (tl : T ≤ L) (cr : Continuous R)
    (many : ∀ d > (0:ℝ), ∃ ε ∈ Ioo 0 d,
      ∃ C ⊆ innerBand f g a (2*T) ∩ actionBand f g F G T R ε,
      IsCompact C ∧ IsConnected C ∧ (∃ x ∈ C, depthAction F G x = R x) ∧
        ∃ y ∈ C, T ≤ cutoff y) : ∃ C, ActionTrace f g F G a T R C := by
  let A := fun _ : ℝ => {x | depthAction F G x = R x}
  let B := fun _ : ℝ => {x | T ≤ cutoff x}
  have ca : IsClosed {p : ℝ × DepthTriple | p.2 ∈ A p.1} :=
    isClosed_eq ((depthAction_cont e j).comp continuous_snd) (cr.comp continuous_snd)
  have cb : IsClosed {p : ℝ × DepthTriple | p.2 ∈ B p.1} :=
    isClosed_le continuous_const (cutoff_cont.comp continuous_snd)
  obtain ⟨C,sub,co,cn,hit,y,hy,lo⟩ := compact_connected_limit
    (compact_inner_band hf hg cf cg ap (2*T)) (actionBand f g F G T R) A B
    (actionBand_closed cf cg e j cr T) ca cb many
  have data (p) (hp : p ∈ C) := actionBand_zero (sub hp).1.2 (sub hp).2
  refine ⟨C,co,cn,?_,fun p hp => (data p hp).2.1,?_,fun p hp => (data p hp).2.2,
    hit,y,hy,le_antisymm (data _ hy).1 lo⟩
  · exact fun _ hp => ⟨⟨(sub hp).1.1.1,(data _ hp).1⟩,(sub hp).1.2⟩
  exact fun _ hp => (sub hp).1.2.strict_gap w ((data _ hp).1.trans tl)


/-- One lower depth and one interval of action values work for every
continuous test with the stated lower bound and top value. -/
theorem forced_action_trace (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∃ d > (0:ℝ), ∀ c ∈ Icc 0 d, ∀ R : DepthTriple → ℝ,
      Continuous R → (∀ p, c ≤ R p) → (∀ p, T ≤ cutoff p → R p = c) →
      ∃ C, ActionTrace f g F G a T R C := by
  obtain ⟨v⟩ := inherit_inner w hf hg cf cg (show 0 < 4*T by positivity) (by linarith)
  obtain ⟨δ,hδ,apart⟩ := exit_band_separation v hf hg cf cg tp (by linarith)
  obtain ⟨β,d,dp,paths⟩ := terrain_passage hf hg cf cg e j tp
  refine ⟨δ,hδ,d,dp,?_⟩
  intro z hz R cr lo top
  apply action_trace_limit w hf hg cf cg e j hδ.1 (by linarith) cr
  intro η hp
  obtain ⟨ε,ep,sm⟩ := exists_between (lt_min hp tp)
  obtain ⟨ed,et⟩ := lt_min_iff.mp sm
  have path := paths ε ⟨ep,et⟩
  have pass : Passage (terrainU F G T ε) β z :=
    ⟨path.low,path.high,fun x hx i => hz.2.trans_lt (path.ends x hx i),
      fun x hx i l => hz.2.trans_lt (path.rail x hx i l)⟩
  obtain ⟨C,co,cn,data,hit,y,hy,up⟩ := smooth_trace w hf hg cf cg e j ep et tl
    pass hz.1 cr lo top
  have ub (p) (h : p ∈ C) : cutoff p ≤ 2*T := by
    have b := (data p h).2.1
    linarith only [b,et]
  have bt := apart C co cn (fun p h => ⟨(data p h).1,by linarith only [ub p h]⟩)
  refine ⟨ε,⟨ep,ed⟩,C,?_,co,cn,hit,y,hy,up⟩
  intro p h
  have lower := lt_of_not_ge fun bad => bt p h y hy bad up
  exact ⟨⟨⟨lower.le,ub p h⟩,(data p h).1⟩,(data p h).2⟩

theorem zero_action_trace (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∃ C, ActionTrace f g F G a T (fun _ => 0) C := by
  obtain ⟨u,hu,_,p,k⟩ := forced_action_trace w hf hg cf cg e j tp tl
  exact ⟨u,hu,k 0 ⟨le_rfl,p.le⟩ (fun _ => 0) continuous_const
    (fun _ => le_rfl) (fun _ _ => rfl)⟩

end SquarePeg.ArcReturn.PairedDepths
end
