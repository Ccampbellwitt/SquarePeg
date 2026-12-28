import SquarePeg.PairedDepthsOuterTrace
import SquarePeg.PairedDepthsShareSeparation

/-!
# The compact set of all exact contacts for one action request

The share may depend on the outer marks, while the action request
may also depend on the retreat. This difference is material when two
placements have identical outer marks.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

def outerMarks (p : DepthTriple) := (p.1,p.2.1)

def leftShare (f g : ℝ → ℝ) (p : DepthTriple) :=
  leftChange f p.1 p.2.1 p.2.2 / outerGap f g p

def exactContacts (f g F G : ℝ → ℝ) (a T : ℝ) (R : DepthTriple → ℝ) :=
  innerBand f g a (2*T) ∩ {p | depthAction F G p = R p}

structure AllShares (f g : ℝ → ℝ) (E : Set DepthTriple) : Prop where
  compact : IsCompact E
  inner : ∀ p ∈ E, NonnegativeInner f g p
  positive : ∀ p ∈ E, 0 < outerGap f g p
  hit : ∀ θ : ℝ × ℝ → ℝ, Continuous θ → (∀ x, θ x ∈ Icc 0 1) →
    ∃ p ∈ E, leftShare f g p = θ (outerMarks p)

variable {f g F G : ℝ → ℝ} {L T a : ℝ} {E : Set DepthTriple} {p : DepthTriple}

theorem change_sum (d : NonnegativeInner f g p) :
    leftChange f p.1 p.2.1 p.2.2 + rightChange g p.1 p.2.1 p.2.2 = outerGap f g p := by
  unfold leftChange rightChange outerGap
  linarith only [d.inner]

theorem leftShare_range (d : NonnegativeInner f g p) (pos : 0 < outerGap f g p) :
    leftShare f g p ∈ Icc 0 1 := by
  refine ⟨div_nonneg d.left pos.le,(div_le_iff₀ pos).mpr ?_⟩
  linarith only [change_sum d,d.right]

theorem forced_all_shares (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∃ d > (0:ℝ), ∀ c ∈ Icc 0 d, ∀ R : DepthTriple → ℝ,
      Continuous R → (∀ p, c ≤ R p) → (∀ p, FlowCut.straddles T p → R p = c) →
      AllShares f g (exactContacts f g F G a T R) := by
  obtain ⟨a,ha,d,dp,tr⟩ := forced_outer_trace w hf hg cf cg e j tp tl
  refine ⟨a,ha,d,dp,?_⟩
  intro c hc R cr lo wall
  refine ⟨(compact_inner_band hf hg cf cg ha.1 _).inter_right
    (isClosed_eq (depthAction_cont e j) cr),fun _ h => h.1.2,?_,?_⟩
  · exact fun _ h => h.1.2.strict_gap w (h.1.1.2.trans (by linarith))
  intro θ ct rng
  obtain ⟨C,z⟩ := tr θ ct rng c hc R cr lo wall
  obtain ⟨p,hp,eq⟩ := z.exact_hit
  exact ⟨p,⟨z.band hp,eq⟩,(div_eq_iff (z.positive p hp).ne').mpr (z.share p hp).1⟩

end SquarePeg.ArcReturn.PairedDepths
end
