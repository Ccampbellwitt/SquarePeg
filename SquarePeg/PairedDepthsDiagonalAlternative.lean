import SquarePeg.PairedDepthsDiagonalShare

/-!
# The diagonal test on one fixed shift

If the exact set does not itself contain equal diagonals, take a
directed pair. Either there is a positive equal-diagonal witness
between the two retreats or the diagonal test provides a label on
the entire nonnegative part of their interval.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set ShiftLine Diagonal

variable {f g F G : ℝ → ℝ} {s t h H L T : ℝ} {E : Set DepthTriple}

def PositiveDiagonal (f g : ℝ → ℝ) (L D : ℝ) (p : DepthTriple) :=
  0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1 ∧ cutoff p < L ∧ p.2.1-p.1 = D ∧
  retreatGap f g p.1 p.2.1 p.2.2 = 0 ∧ 0 < outerGap f g p ∧ equalTest f g p = 0

theorem PositiveDiagonal.geometry {D : ℝ} (d : PositiveDiagonal f g L D (s,t,h)) :
    ‖first f g s t h‖^2 = ‖second f g s t h‖^2 ∧
    dot (first f g s t h) (second f g s t h) < 0 ∧
    (midDiff f g s t h).im < 0 := by
  obtain ⟨hp,_,_,_,q,p,e⟩ := d
  refine ⟨equalTest_iff.mp e,equalTest_dot_neg e hp (q.trans_lt p),?_⟩
  rw [midDiff_eq,coords_im]
  linarith only [p,q]

theorem DirectedPair.label_or_diagonal (d : DirectedPair f g s t h H)
    (w : CornerLift (innerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (size : max s t ≤ 2*T) (tl : 2*T ≤ L)
    (lo : NonnegativeInner f g (s,t,h)) (hi : NonnegativeInner f g (s,t,H)) :
    (∃ y ∈ Ioo h H, PositiveDiagonal f g (6*T) (t-s) (placement f g s t y)) ∨
      Labelled f g s t h H := by
  let tag := equalTest f g ∘ placement f g s t
  have first (x : ℝ) (i : NonnegativeInner f g (s,t,x)) :
      tag x = equalTest f g (s,t,x) := by
    have z : earlierHeight f g s t x = x := i.inner
    simp only [tag,Function.comp_apply,placement,z,sub_add_cancel]
  have opp : tag h * tag H < 0 := by rw [first _ lo,first _ hi]; exact d.opp
  have agree (y : ℝ) (hy : y ∈ Icc h H) (z : A f g s t y+B f g s t y = 0) :
      0 < tag y * A f g s t y := by
    have bd := hy.2.trans_lt hi.depth
    have nz := nonzero w (size.trans tl) (lo.pos.le.trans hy.1) bd
    have ne : A f g s t y ≠ 0 := fun h => nz ⟨h,by linarith only [h,z]⟩
    have st := stationary hf hg bd z
    unfold tag
    rw [Function.comp_apply,placement,equalTest_stationary st,← (values f g s t y).1,mul_assoc]
    exact mul_pos st.pos (mul_self_pos.mpr ne)
  by_cases has : ∃ y ∈ Icc h H, 0 ≤ A f g s t y+B f g s t y ∧ tag y = 0
  · obtain ⟨y,hy,p,e⟩ := has
    have pos := p.lt_of_ne (fun k => (left_ne_zero_of_mul (agree _ hy k.symm).ne') e)
    have a : h < y := hy.1.lt_of_ne (by rintro rfl; simp [e] at opp)
    have b : y < H := hy.2.lt_of_ne (by rintro rfl; simp [e] at opp)
    obtain ⟨kp,dep,sz,sh,eq⟩ := placement_marks hf hg (lo.pos.le.trans hy.1) (b.trans hi.depth)
    exact .inl ⟨y,⟨a,b⟩,kp,dep,sz.trans_le (by linarith only [size]),sh,eq,
      pos.trans_eq (placement_gap _ _ _ _ _).symm,e⟩
  exact .inr ⟨tag,⟨(equalTest_cont cf cg).comp (continuous_placement cf cg s t),
    fun y hy up zero => has ⟨y,hy,up,zero⟩,agree⟩,opp⟩

/-- The two placements on this branch are both exact hits at the same
outer marks. All further separating tests may be chosen after the pair. -/
structure DoubleRetreat (f g F G : ℝ → ℝ) (T s t h H : ℝ) : Prop where
  direction : DirectedPair f g s t h H
  labels : Labelled f g s t h H
  three : ThreeOnShift f g s t h H
  ordered : ∃ a b, OrderedDual f g F G s t h H a b
  crossing : ∀ Ψ : DepthTriple → ℝ, Continuous Ψ → SeparatesSigns f g Ψ →
    ∃ K, TransverseFamily f g Ψ (6*T) (t-s) K ∧
      K ⊆ range (move (h := h) (H := H) f g s t)

/-- The positive witness may be an original hit or may lie strictly
between the two inner pairs of a directed double retreat. -/
theorem forced_diagonal_alternative (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, let E := exactContacts f g F G a T (fun _ => 0)
      AllShares f g E ∧ ((∃ p ∈ E, equalTest f g p = 0) ∨
        ∃ s t h H, (s,t,h) ∈ E ∧ (s,t,H) ∈ E ∧ DirectedPair f g s t h H ∧
          ((∃ y ∈ Ioo h H, PositiveDiagonal f g (6*T) (t-s) (placement f g s t y)) ∨
            DoubleRetreat f g F G T s t h H)) := by
  obtain ⟨l⟩ := inherit_inner w hf hg cf cg (show 0 < 4*T by positivity) (by linarith)
  obtain ⟨a,ha,b,bp,k⟩ := forced_all_shares w hf hg cf cg e j tp tl
  have all := k 0 ⟨le_rfl,bp.le⟩ (fun _ => 0) continuous_const
    (fun _ => le_rfl) (fun _ _ => rfl)
  refine ⟨a,ha,all,?_⟩
  by_cases has : ∃ p ∈ exactContacts f g F G a T (fun _ => 0), equalTest f g p = 0
  · exact .inl has
  push_neg at has
  obtain ⟨s,t,h,H,hp,hq,d⟩ := all.diagonal_pair cf cg
    (fun _ _ _ i => all.exact_shift hf hg cf cg e j i) has
  refine .inr ⟨s,t,h,H,hp,hq,d,?_⟩
  have size : max s t ≤ 2*T := hp.1.1.2
  have lo := all.inner _ hp
  have hi := all.inner _ hq
  have gap := sub_pos.mp (all.positive _ hq)
  have lt : 6*T ≤ L := by linarith
  rcases d.label_or_diagonal l hf hg cf cg size (by linarith) lo hi with alt|lab
  · exact .inl alt
  have run := lab.inside l cf cg (size.trans (by linarith)) d.lt lo hi gap
  exact .inr ⟨d,lab,run.three hf hg cf cg e j hi gap hp.2 hq.2,
    run.ordered w hf hg cf cg e j size lt lo.pos hi.depth gap,
    fun _ => transverse w hf hg cf cg size lt d.lt lo hi gap lab⟩

end SquarePeg.ArcReturn.PairedDepths
end
