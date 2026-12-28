import SquarePeg.PairedDepthsShiftArc

/-! # A passage in the actual placement space -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

/-- A connected set of inner placements with one shift and one strict
gap sign, containing both endpoint directions. -/
structure ShiftPassage (f g : ℝ → ℝ) (L D : ℝ) (K : Set DepthTriple) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  marks : ∀ p ∈ K, 0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1 ∧ cutoff p < L ∧
    p.2.1 - p.1 = D ∧ retreatGap f g p.1 p.2.1 p.2.2 = 0
  signs : (∀ p ∈ K, 0 < outerGap f g p ∧ 0 ≤ leftChange f p.1 p.2.1 p.2.2 ∧
    0 ≤ rightChange g p.1 p.2.1 p.2.2) ∨
    (∀ p ∈ K, outerGap f g p < 0 ∧ leftChange f p.1 p.2.1 p.2.2 ≤ 0 ∧
    rightChange g p.1 p.2.1 p.2.2 ≤ 0)
  first : ∃ p ∈ K, leftChange f p.1 p.2.1 p.2.2 = 0
  second : ∃ p ∈ K, rightChange g p.1 p.2.1 p.2.2 = 0

variable {f g : ℝ → ℝ} {L D s t y : ℝ} {K : Set DepthTriple}

namespace ShiftPassage

theorem gap (d : ShiftPassage f g L D K) {p : DepthTriple} (hp : p ∈ K) :
    outerGap f g p ≠ 0 :=
  d.signs.elim (fun h => (h p hp).1.ne') (fun h => (h p hp).1.ne)

theorem sum (d : ShiftPassage f g L D K) {p : DepthTriple} (hp : p ∈ K) :
    leftChange f p.1 p.2.1 p.2.2 + rightChange g p.1 p.2.1 p.2.2 = outerGap f g p := by
  have h := (d.marks p hp).2.2.2.2
  unfold retreatGap at h
  unfold leftChange rightChange outerGap
  linarith only [h]

/-- The share request may depend on all three coordinates, including the retreat. -/
theorem hit (d : ShiftPassage f g L D K) (cf : Continuous f) (cg : Continuous g)
    (θ : DepthTriple → ℝ) (c : ContinuousOn θ K) (r : MapsTo θ K (Icc 0 1)) :
    ∃ p ∈ K, leftChange f p.1 p.2.1 p.2.2 = θ p * outerGap f g p ∧
      rightChange g p.1 p.2.1 p.2.2 = (1-θ p) * outerGap f g p := by
  have ca : ContinuousOn (leftShare f g) K := by
    unfold leftShare
    apply ContinuousOn.div₀
    · unfold leftChange; fun_prop
    · unfold outerGap; fun_prop
    exact fun _ hp => d.gap hp
  obtain ⟨x,hx,xz⟩ := d.first
  obtain ⟨y,hy,yz⟩ := d.second
  have lo : leftShare f g x = 0 := by unfold leftShare; rw [xz,zero_div]
  have hi : leftShare f g y = 1 := by
    unfold leftShare
    rw [← d.sum hy,yz,add_zero]
    have ne := d.gap hy
    rw [← d.sum hy,yz,add_zero] at ne
    exact div_self ne
  obtain ⟨p,hp,e⟩ := d.connected.2.intermediate_value hx hy (ca.sub c)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨sub_nonpos.mpr (lo.trans_le (r hx).1),
      sub_nonneg.mpr ((r hy).2.trans_eq hi.symm)⟩)
  have a := (div_eq_iff (d.gap hp)).mp (sub_eq_zero.mp e)
  exact ⟨p,hp,a,by linarith only [d.sum hp,a]⟩

theorem equal (d : ShiftPassage f g L D K) (cf : Continuous f) (cg : Continuous g) :
    ∃ p ∈ K, leftChange f p.1 p.2.1 p.2.2 = rightChange g p.1 p.2.1 p.2.2 ∧
      leftChange f p.1 p.2.1 p.2.2 ≠ 0 := by
  obtain ⟨p,hp,a,b⟩ := d.hit cf cg (fun _ => 1/2) continuousOn_const
    (fun _ _ => ⟨by norm_num,by norm_num⟩)
  exact ⟨p,hp,by linarith only [a,b],by rw [a]; exact mul_ne_zero (by norm_num) (d.gap hp)⟩

end ShiftPassage

namespace ShiftLine

def placement (f g : ℝ → ℝ) (s t y : ℝ) : DepthTriple :=
  let k := earlierHeight f g s t y
  (s-y+k,t-y+k,k)

theorem continuous_placement (cf : Continuous f) (cg : Continuous g) (s t : ℝ) :
    Continuous (placement f g s t) := by unfold placement earlierHeight; fun_prop

theorem placement_marks (hf : InCone f) (hg : InCone g)
    (pos : 0 ≤ y) (bound : y < min s t) :
    let p := placement f g s t y
    0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1 ∧ cutoff p < 3 * max s t ∧
      p.2.1 - p.1 = t-s ∧ retreatGap f g p.1 p.2.1 p.2.2 = 0 := by
  have l := sub_pos.mpr (lt_min_iff.mp bound).1
  have r := sub_pos.mpr (lt_min_iff.mp bound).2
  obtain ⟨fp,fl⟩ := hf.2 _ l
  obtain ⟨gp,gl⟩ := hg.2 _ r
  simp only [placement,earlierHeight,cutoff,retreatGap,add_sub_cancel_right]
  refine ⟨add_pos fp gp,lt_min (by linarith) (by linarith),max_lt ?_ ?_,by ring,by ring⟩
  all_goals linarith only [fl,gl,pos,le_max_left s t,le_max_right s t]

theorem placement_gap (f g : ℝ → ℝ) (s t y : ℝ) :
    outerGap f g (placement f g s t y) = A f g s t y + B f g s t y :=
  (sum f g s t y).symm

end ShiftLine
end SquarePeg.ArcReturn.PairedDepths
end
