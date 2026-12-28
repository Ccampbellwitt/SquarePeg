import SquarePeg.PairedDepthsBetweenRetreats

/-!
# A universal angle sheet or three stationary placements

At zero action either one sheet already meets every continuous
outer rule, or there is a pair on opposite sheets giving an earlier
stationary point, two more with opposite signs and oscillation of the
inner gap along exactly the same outer fiber.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {T L : ℝ}

structure ThreeOnShift (f g : ℝ → ℝ) (s t h H : ℝ) : Prop where
  earlier : ∃ S T k, FixedShiftStationary f g (t-s) S T k ∧
    S-k < s-H ∧ T-k < t-H ∧ max S T < 3 * max s t
  negative : ∃ S T k, FixedShiftStationary f g (t-s) S T k ∧
    S-k ∈ Ioo (s-H) (s-h) ∧ T-k ∈ Ioo (t-H) (t-h) ∧ leftChange f S T k < 0
  positive : ∃ S T k, FixedShiftStationary f g (t-s) S T k ∧
    S-k ∈ Ioo (s-H) (s-h) ∧ T-k ∈ Ioo (t-H) (t-h) ∧ 0 < leftChange f S T k
  middle : ∃ y ∈ Ioo h H, retreatGap f g s t y = 0
  below : ∃ u ∈ Ioo h H, retreatGap f g s t u < 0
  above : ∃ v ∈ Ioo h H, 0 < retreatGap f g s t v

theorem sheet_or_three_stationary (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ a ∈ Ioo 0 T, ∃ l : CornerLift (innerVector f g) (4*T),
      let E := exactContacts f g F G a T (fun _ => 0)
      SingleSheet l E ∨ ∃ s t h H, (s,t,h) ∈ E ∧ (s,t,H) ∈ E ∧ h < H ∧
        AcrossSheets l s t h H ∧ ThreeOnShift f g s t h H := by
  obtain ⟨l⟩ := inherit_inner w hf hg cf cg (show 0 < 4*T by positivity) (by linarith)
  obtain ⟨a,ha,d,dp,k⟩ := forced_all_shares w hf hg cf cg e j tp tl
  have data := k 0 ⟨le_rfl,dp.le⟩ (fun _ => 0) continuous_const
    (fun _ => le_rfl) (fun _ _ => rfl)
  refine ⟨a,ha,l,?_⟩
  rcases data.sheets l (fun _ h => by linarith only [h.1.1.2]) with u|
    ⟨s,t,h,H,lo,hi,order,split⟩
  · exact Or.inl u
  right
  obtain ⟨hs,ht⟩ := max_le_iff.mp (show max s t ≤ 2*T from hi.1.1.2)
  have gap : H < f s + g t := sub_pos.mp (data.positive _ hi)
  have same : depthAction F G (s,t,h) = depthAction F G (s,t,H) :=
    (show depthAction F G (s,t,h) = 0 from lo.2).trans
      (show depthAction F G (s,t,H) = 0 from hi.2).symm
  obtain ⟨b,n,p⟩ := three_stationary l hf hg cf cg e j (s := s) (t := t)
    (by linarith) (by linarith) lo.1.2 hi.1.2 order gap hi.2 split
  obtain ⟨S,U,z,st,i,_⟩ := id p
  obtain ⟨below,above⟩ := gap_oscillation e j same gap st i
  exact ⟨s,t,h,H,lo,hi,order,split,b,n,p,inner_between_actions e j order same,below,above⟩

end SquarePeg.ArcReturn.PairedDepths
end
