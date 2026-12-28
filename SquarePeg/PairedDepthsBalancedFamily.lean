import SquarePeg.PairedDepthsDiagonalAlternative

/-! # The balanced witness on a connected equal-diagonal family -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Diagonal

variable {f g F G : ℝ → ℝ} {K : Set DepthTriple} {L D s t h H T : ℝ}

/-- The two remaining possibilities at equal absolute gaps. The first is
a nonsquare rectangle, the second has distinct diagonal midpoints. -/
def BalancedShape (f g : ℝ → ℝ) (s t h : ℝ) : Prop :=
  ‖first f g s t h‖^2 = ‖second f g s t h‖^2 ∧
    ((midDiff f g s t h = 0 ∧ 0 < dot (first f g s t h) (second f g s t h) ∧
      dot (alongSide f s h) (acrossSide f g s t h) = 0 ∧
      0 < ‖acrossSide f g s t h‖ ∧ ‖acrossSide f g s t h‖ < ‖alongSide f s h‖) ∨
     (dot (first f g s t h) (second f g s t h) = 0 ∧
      midDiff f g s t h = coords 0 (-outerGap f g (s,t,h)) ∧
      0 < (midDiff f g s t h).im))

theorem TransverseFamily.balanced (d : TransverseFamily f g (equalTest f g) L D K)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g) :
    ∃ s t h, (s,t,h) ∈ K ∧ outerGap f g (s,t,h) < 0 ∧
      |retreatGap f g s t h| = |outerGap f g (s,t,h)| ∧ BalancedShape f g s t h := by
  obtain ⟨s,t,h,hp,n,k⟩ := Diagonal.balanced cf cg d.connected d.nonpos d.disjoint d.inner d.outer
  have test := d.test _ hp
  obtain ⟨pos,dep,_⟩ := d.marks _ hp
  refine ⟨s,t,h,hp,n,?_,equalTest_iff.mp test,?_⟩
  · rcases k with e|e <;> simp only [e,abs_neg]
  rcases k with e|e
  · exact .inl (equalTest_rectangle test (meanSpan_pos hf hg pos dep) n e).2
  exact .inr (equalTest_perpendicular test pos n e).2

theorem DoubleRetreat.diagonal_family (d : DoubleRetreat f g F G T s t h H)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g) :
    ∃ K, TransverseFamily f g (equalTest f g) (6*T) (t-s) K ∧
      (∀ p ∈ K, ‖first f g p.1 p.2.1 p.2.2‖^2 = ‖second f g p.1 p.2.1 p.2.2‖^2) ∧
      ∃ S U k, (S,U,k) ∈ K ∧ outerGap f g (S,U,k) < 0 ∧
        |retreatGap f g S U k| = |outerGap f g (S,U,k)| ∧ BalancedShape f g S U k := by
  obtain ⟨K,family,_⟩ := d.crossing _ (equalTest_cont cf cg) (equalTest_separates f g)
  exact ⟨K,family,fun p hp => equalTest_iff.mp (family.test p hp),family.balanced hf hg cf cg⟩

/-- All marks are positive and bounded. At a positive witness the
diagonals have negative dot product and miss bisection. In the other
case a whole equal-diagonal family is available at one nonzero shift. -/
theorem forced_diagonal_geometry (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    (∃ D s t h, PositiveDiagonal f g (6*T) D (s,t,h) ∧
      ‖first f g s t h‖^2 = ‖second f g s t h‖^2 ∧
      dot (first f g s t h) (second f g s t h) < 0 ∧ (midDiff f g s t h).im < 0) ∨
    (∃ D ≠ 0, ∃ K, TransverseFamily f g (equalTest f g) (6*T) D K ∧
      (∀ p ∈ K, ‖first f g p.1 p.2.1 p.2.2‖^2 = ‖second f g p.1 p.2.1 p.2.2‖^2) ∧
      ∃ s t h, (s,t,h) ∈ K ∧ outerGap f g (s,t,h) < 0 ∧
        |retreatGap f g s t h| = |outerGap f g (s,t,h)| ∧ BalancedShape f g s t h) := by
  obtain ⟨a,_,all,alt⟩ := forced_diagonal_alternative w hf hg cf cg e j tp tl
  rcases alt with ⟨⟨s,t,h⟩,hp,z⟩|⟨s,t,h,H,_,_,_,⟨y,_,k⟩|d⟩
  · have i := all.inner _ hp
    have k : PositiveDiagonal f g (6*T) (t-s) (s,t,h) := by
      refine ⟨i.pos,i.depth,hp.1.1.2.trans_lt (by linarith),rfl,?_,all.positive _ hp,z⟩
      unfold retreatGap
      linarith only [i.inner]
    exact .inl ⟨_,s,t,h,k,k.geometry⟩
  · exact .inl ⟨_,_,_,_,k,k.geometry⟩
  exact .inr ⟨t-s,left_ne_zero_of_mul d.direction.direction.ne',d.diagonal_family hf hg cf cg⟩

end SquarePeg.ArcReturn.PairedDepths
end
