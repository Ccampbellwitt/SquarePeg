import SquarePeg.PairedDepthsShiftPassage

/-! # Every sufficiently small chart contains a fixed-shift passage -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set ShiftLine

variable {f g F G : ℝ → ℝ} {L T s t l r : ℝ}

theorem ShiftLine.passage (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g)
    (size : max s t ≤ 2*T) (pos : 0 < l) (bound : r < min s t)
    (arc : SignArc (A f g s t) (B f g s t) l r ∨
      SignArc (-(A f g s t)) (-(B f g s t)) l r) :
    ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧
      ShiftPassage f g (6*T) (t-s) (placement f g s t '' Icc a b) := by
  have aux : ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧
      ((∀ z ∈ Icc a b, 0 ≤ A f g s t z ∧ 0 ≤ B f g s t z ∧
        0 < A f g s t z + B f g s t z) ∨
       (∀ z ∈ Icc a b, A f g s t z ≤ 0 ∧ B f g s t z ≤ 0 ∧
        A f g s t z + B f g s t z < 0)) ∧
      ((A f g s t a = 0 ∧ B f g s t b = 0) ∨
        (B f g s t a = 0 ∧ A f g s t b = 0)) := by
    rcases arc with ⟨a,b,la,ab,br,h,e⟩|⟨a,b,la,ab,br,h,e⟩
    · exact ⟨a,b,la,ab,br,.inl h,e⟩
    refine ⟨a,b,la,ab,br,.inr ?_,by simpa using e⟩
    intro z hz
    have n := h z hz
    simp only [Pi.neg_apply] at n
    exact ⟨by linarith [n.1],by linarith [n.2.1],by linarith [n.2.2]⟩
  obtain ⟨a,b,la,ab,br,h,e⟩ := aux
  have cp := continuous_placement cf cg s t
  refine ⟨a,b,la,ab,br,isCompact_Icc.image cp,
    (isConnected_Icc ab.le).image _ cp.continuousOn,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,d,c,k⟩ := placement_marks hf hg (pos.le.trans (la.trans hz.1))
      ((hz.2.trans br).trans_lt bound)
    exact ⟨p,d,c.trans_le (by linarith only [size]),k⟩
  · rcases h with h|h
    · left
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,y,j⟩ := h z hz
      exact ⟨j.trans_eq (placement_gap _ _ _ _ _).symm,x.trans_eq (values _ _ _ _ _).1,
        y.trans_eq (values _ _ _ _ _).2⟩
    right
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,y,j⟩ := h z hz
    exact ⟨(placement_gap _ _ _ _ _).trans_lt j,(values _ _ _ _ _).1.symm.trans_le x,
      (values _ _ _ _ _).2.symm.trans_le y⟩
  · rcases e with h|h
    · exact ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr ab.le),(values _ _ _ _ _).1.symm.trans h.1⟩
    exact ⟨_,mem_image_of_mem _ (right_mem_Icc.mpr ab.le),(values _ _ _ _ _).1.symm.trans h.2⟩
  rcases e with h|h
  · exact ⟨_,mem_image_of_mem _ (right_mem_Icc.mpr ab.le),(values _ _ _ _ _).2.symm.trans h.2⟩
  exact ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr ab.le),(values _ _ _ _ _).2.symm.trans h.1⟩

/-- A single passage works for all continuous placement-dependent shares.
The exact contact at the reference outer marks need not lie on the passage. -/
theorem forced_shift_passage (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ s t h a b, max s t ≤ 2*T ∧ NonnegativeInner f g (s,t,h) ∧
      depthAction F G (s,t,h) = 0 ∧ h ≤ a ∧ a < b ∧ b < min s t ∧
      ShiftPassage f g (6*T) (t-s) (placement f g s t '' Icc a b) := by
  obtain ⟨δ,_,_,alt⟩ := forced_shift_arc w hf hg cf cg e j tp tl
  rcases alt with ⟨s,t,h,m,hp,_,bd,p⟩|⟨s,t,h,H,hp,hq,_,run,_⟩
  · obtain ⟨a,b,ha,ab,bm,k⟩ :=
      passage hf hg cf cg hp.1.1.2 hp.1.2.pos bd (.inl p)
    exact ⟨s,t,h,a,b,hp.1.1.2,hp.1.2,hp.2,ha,ab,bm.trans_lt bd,k⟩
  obtain ⟨x,y,hx,_,yh,_,_,_,_,n⟩ := run
  have bd := yh.trans hq.1.2.depth
  obtain ⟨a,b,xa,ab,by',k⟩ :=
    passage hf hg cf cg hp.1.1.2 (hp.1.2.pos.trans hx) bd (.inr n)
  exact ⟨s,t,h,a,b,hp.1.1.2,hp.1.2,hp.2,hx.le.trans xa,ab,by'.trans_lt bd,k⟩

end SquarePeg.ArcReturn.PairedDepths
end
