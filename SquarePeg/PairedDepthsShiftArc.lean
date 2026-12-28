import SquarePeg.PairedDepthsShiftDichotomy

/-! # Fixed-shift intervals and the equal-action double-retreat branch -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set ShiftLine

variable {f g F G : ℝ → ℝ} {s t h H L T : ℝ}

/-- The signs between the two retreats come from an actual negative
run. The third stationary point uses zero action at the longer one. -/
theorem ShiftLine.InsideRun.three (run : InsideRun f g s t h H)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (large : NonnegativeInner f g (s,t,H)) (gap : H < f s + g t)
    (first : depthAction F G (s,t,h) = 0) (last : depthAction F G (s,t,H) = 0) :
    ThreeOnShift f g s t h H := by
  obtain ⟨a,b,ha,ab,bH,za,zb,opp,_⟩ := run
  have ord := ha.trans (ab.trans bH)
  have same := first.trans last.symm
  have get (y : ℝ) (hy : y ∈ Ioo h H) (z : A f g s t y + B f g s t y = 0) :
      ∃ S T k, FixedShiftStationary f g (t-s) S T k ∧
      S-k ∈ Ioo (s-H) (s-h) ∧ T-k ∈ Ioo (t-H) (t-h) ∧ leftChange f S T k = A f g s t y := by
    let k := earlierHeight f g s t y
    have bound (r : ℝ) : r-y+k-k ∈ Ioo (r-H) (r-h) := by
      rw [add_sub_cancel_right]
      exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
    exact ⟨s-y+k,t-y+k,k,ShiftLine.stationary hf hg (hy.2.trans large.depth) z,
      bound s,bound t,(ShiftLine.values f g s t y).1.symm⟩
  obtain ⟨s₁,t₁,k₁,st₁,i₁,j₁,x⟩ := get a ⟨ha,ab.trans bH⟩ za
  obtain ⟨s₂,t₂,k₂,st₂,i₂,j₂,y⟩ := get b ⟨ha.trans ab,bH⟩ zb
  obtain ⟨lo,hi⟩ := gap_oscillation e j same gap st₁ i₁
  refine ⟨earlier_stationary hf hg cf cg e j large gap last,?_,?_,
    inner_between_actions e j ord same,lo,hi⟩
  · rcases mul_neg_iff.mp opp with ⟨_,n⟩|⟨n,_⟩
    · exact ⟨s₂,t₂,k₂,st₂,i₂,j₂,y.trans_lt n⟩
    exact ⟨s₁,t₁,k₁,st₁,i₁,j₁,x.trans_lt n⟩
  rcases mul_neg_iff.mp opp with ⟨p,_⟩|⟨_,p⟩
  · exact ⟨s₁,t₁,k₁,st₁,i₁,j₁,p.trans_eq x.symm⟩
  exact ⟨s₂,t₂,k₂,st₂,i₂,j₂,p.trans_eq y.symm⟩

/-- Starting only with the outer lift and the analytic hypotheses,
a full interval of one sign at one fixed shift is unavoidable. -/
theorem forced_shift_arc (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, let E := exactContacts f g F G a T (fun _ => 0)
      AllShares f g E ∧ (PositiveArc f g E ∨
        ∃ s t h H, (s,t,h) ∈ E ∧ (s,t,H) ∈ E ∧ h < H ∧
          InsideRun f g s t h H ∧ Labelled f g s t h H ∧ ThreeOnShift f g s t h H) := by
  obtain ⟨l⟩ := inherit_inner w hf hg cf cg (show 0 < 4*T by positivity) (by linarith)
  obtain ⟨a,ha,d,dp,k⟩ := forced_all_shares w hf hg cf cg e j tp tl
  have all := k 0 ⟨le_rfl,dp.le⟩ (fun _ => 0) continuous_const
    (fun _ => le_rfl) (fun _ _ => rfl)
  refine ⟨a,ha,all,?_⟩
  rcases ShiftLine.dichotomy l cf cg all
    (fun _ h => h.1.1.2.trans (by linarith))
    (fun _ h => all.exists_prior hf hg cf cg e j h)
    (fun _ h _ p => (all.prior_strict hf hg cf cg e j h p).2) with arc|
      ⟨s,t,h,H,lo,hi,ord,run,lab⟩
  · exact Or.inl arc
  exact Or.inr ⟨s,t,h,H,lo,hi,ord,run,lab,run.three hf hg cf cg e j hi.1.2
    (sub_pos.mp (all.positive _ hi)) lo.2 hi.2⟩

end SquarePeg.ArcReturn.PairedDepths
end
