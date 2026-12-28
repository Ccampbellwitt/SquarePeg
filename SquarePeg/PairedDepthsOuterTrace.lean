import SquarePeg.PairedDepthsFlowTrace
import SquarePeg.PairedDepthsClosedLimit

/-!
# Simultaneous outer angle and action tests on one connected set

A single lower depth and a single positive interval of actions work
for all continuous angular shares on the two outer marks. The action
request may also inspect the retreat. We take limits in the physical
coordinates, without choosing a flow of the limiting velocity.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Lattice FlowCut Set

structure OuterTrace (f g F G : ℝ → ℝ) (a T : ℝ)
    (θ : ℝ × ℝ → ℝ) (R : DepthTriple → ℝ) (C : Set DepthTriple) : Prop where
  compact : IsCompact C
  connected : IsConnected C
  band : C ⊆ innerBand f g a (2*T)
  positive : ∀ p ∈ C, 0 < outerGap f g p
  share : ∀ p ∈ C,
    leftChange f p.1 p.2.1 p.2.2 = θ (p.1,p.2.1)*outerGap f g p ∧
    rightChange g p.1 p.2.1 p.2.2 = (1-θ (p.1,p.2.1))*outerGap f g p
  above : ∀ p ∈ C, R p ≤ depthAction F G p
  exact_hit : ∃ p ∈ C, depthAction F G p = R p
  crossing : ∃ p ∈ C, straddles T p

variable {f g F G : ℝ → ℝ} {T L a : ℝ} {θ : ℝ × ℝ → ℝ} {R : DepthTriple → ℝ}

theorem outer_trace_limit (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (pa : 0 < a) (tl : 2*T ≤ L) (ct : Continuous θ) (cr : Continuous R)
    (many : ∀ d > (0:ℝ), ∃ ε ∈ Ioo 0 d,
      ∃ C ⊆ innerBand f g a (2*T) ∩ errorBand f g F G θ R ε,
      IsCompact C ∧ IsConnected C ∧ (∃ p ∈ C, depthAction F G p = R p) ∧
        ∃ p ∈ C, straddles T p) :
    ∃ C, OuterTrace f g F G a T θ R C := by
  let A := fun _ : ℝ => {p | depthAction F G p = R p}
  let B := fun _ : ℝ => {p | straddles T p}
  have ca : IsClosed {p : ℝ × DepthTriple | p.2 ∈ A p.1} :=
    isClosed_eq ((depthAction_cont e j).comp continuous_snd) (cr.comp continuous_snd)
  have cb : IsClosed {p : ℝ × DepthTriple | p.2 ∈ B p.1} := by
    simp only [B,straddles,mem_setOf_eq,setOf_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (cutoff_cont.comp continuous_snd))
  obtain ⟨C,sub,co,cn,hit,top⟩ := compact_connected_limit
    (compact_inner_band hf hg cf cg pa (2*T)) (errorBand f g F G θ R) A B
    (error_closed cf cg e j ct cr) ca cb many
  refine ⟨C,co,cn,fun _ hp => (sub hp).1,
    fun _ hp => (sub hp).1.2.strict_gap w ((sub hp).1.1.2.trans tl),
    ?_,fun _ hp => (sub hp).2.1,hit,top⟩
  intro p hp
  have l := (sub hp).2.2
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at l
  refine ⟨l,?_⟩
  have sum : leftChange f p.1 p.2.1 p.2.2 + rightChange g p.1 p.2.1 p.2.2 = outerGap f g p := by
    unfold leftChange rightChange outerGap
    linarith only [(sub hp).1.2.inner]
  linarith only [l,sum]

/-- A single physical band works for all continuous outer share rules,
all levels in a positive interval and all the allowed action requests. -/
theorem forced_outer_trace (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∃ d > (0:ℝ), ∀ θ : ℝ × ℝ → ℝ, Continuous θ →
      (∀ x, θ x ∈ Icc 0 1) → ∀ c ∈ Icc 0 d, ∀ R : DepthTriple → ℝ,
      Continuous R → (∀ p, c ≤ R p) → (∀ p, straddles T p → R p = c) →
      ∃ C, OuterTrace f g F G a T θ R C := by
  obtain ⟨l⟩ := inherit_inner w hf hg cf cg (show 0 < 4*T by positivity) (by linarith)
  obtain ⟨a,ha,apart⟩ := exit_band_separation l hf hg cf cg tp (by linarith)
  obtain ⟨b,d,dp,paths⟩ := ShiftChart.passage hf hg cf cg e j tp
  refine ⟨a,ha,d,dp,?_⟩
  intro θ ct rng c hc R cr low wall
  apply outer_trace_limit w hf hg cf cg e j ha.1 (by linarith) ct cr
  intro η pos
  obtain ⟨ε,ep,small⟩ := exists_between pos
  obtain ⟨P,v,ap⟩ := exists_approx tp ep ct rng
  have pass (x : Vec) := paths _ (v.at_slice x)
  have path : Passage (action P F G T) b c :=
    ⟨(pass 0).low,(pass 0).high,fun x hx edge => hc.2.trans_lt ((pass x).ends x hx edge),
      fun x hx t u => hc.2.trans_lt ((pass x).rail x hx t u)⟩
  obtain ⟨C,co,cn,data,hit,y,hy,up⟩ :=
    approximate_trace w hf hg cf cg e j v tl ap path hc.1 cr low wall
  have bt := apart C co cn
    (fun p h => ⟨(data p h).1,by linarith only [(data p h).2.1]⟩)
  refine ⟨ε,⟨ep,small⟩,C,?_,co,cn,hit,y,hy,up⟩
  intro p h
  have lower := lt_of_not_ge fun bad => bt p h y hy bad up.2
  exact ⟨⟨⟨lower.le,(data p h).2.1⟩,(data p h).1⟩,(data p h).2.2⟩

theorem zero_outer_trace (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∀ θ : ℝ × ℝ → ℝ, Continuous θ →
      (∀ x, θ x ∈ Icc 0 1) → ∃ C, OuterTrace f g F G a T θ (fun _ => 0) C := by
  obtain ⟨a,ha,d,dp,tr⟩ := forced_outer_trace w hf hg cf cg e j tp tl
  exact ⟨a,ha,fun θ ct rng => tr θ ct rng 0 ⟨le_rfl,dp.le⟩ (fun _ => 0)
    continuous_const (fun _ => le_rfl) (fun _ _ => rfl)⟩

end SquarePeg.ArcReturn.PairedDepths
end
