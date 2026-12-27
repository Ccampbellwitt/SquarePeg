import SquarePeg.RayEscape
import SquarePeg.RayShort

/-!
# Prescribing the displacement in short-arc order

For small spacing the nonpositive dot product already puts the
whole family on short arcs, up to one half turn of the labels.
Specify the vector field after correcting the order.
-/

noncomputable section
namespace SquarePeg.RayPatch
open Set Real ChartBundle InvariantFour BalancedContinuum BalancedCoverage
  GapSlice MovingDefect RayEscape RayShort Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {β η : ℝ} {q : Four} {W : Four → ℂ}

theorem twice (D : ChartData γ) (hq : q ∈ slots γ β) :
    rot (rot q) ∈ slots γ β := by
  obtain ⟨s,p,rfl⟩ := hq
  have h := turn_rot D.periodic (s+β/2) (1-β) (turn p)
  rw [sub_sub_cancel,turn_rot D.periodic] at h
  exact ⟨_,_,h⟩

theorem relabel (D : ChartData γ) (hb : 0 < β) (hs : η < 1/4)
    (loc : ∀ q ∈ slots γ β, Ray q → Short γ β η q ∨ Short γ β η (rot (rot q))) :
    ∃ P : Four → Four, Continuous P ∧ ∀ q ∈ slots γ β, Ray q →
      Short γ β η (P q) ∧ P q ∈ slots γ β ∧ Ray (P q) ∧
      defect (P q) = defect q ∧ shape (P q) = shape q ∧ (Free (P q) ↔ Free q) := by
  let L := {q | Short γ β η q}
  let R := {q | Short γ β η (rot (rot q))}
  have cl : IsClosed L := (RayShort.compact D β η).isClosed
  have cr : IsClosed R := cl.preimage (continuous_rot.comp continuous_rot)
  have dis : Disjoint L R :=
    disjoint_left.mpr (fun _ l r => RayShort.disjoint D hb hs l r)
  obtain ⟨w,lw,rw',_⟩ := exists_continuous_zero_one_of_isClosed cl cr dis
  let P : Four → Four := fun q => (1-w q) • q + w q • rot (rot q)
  have cp : Continuous P := ((continuous_const.sub w.continuous).smul continuous_id).add
    (w.continuous.smul (continuous_rot.comp continuous_rot))
  refine ⟨P,cp,?_⟩
  intro q hq r
  rcases loc q hq r with h|h
  · rw [show P q = q by simp [P,lw (show q ∈ L from h)]]
    exact ⟨h,hq,r,rfl,rfl,Iff.rfl⟩
  · rw [show P q = rot (rot q) by simp [P,rw' (show q ∈ R from h)]]
    refine ⟨h,twice D hq,?_,?_,?_,?_⟩
    · simpa only [Ray,imbalance_rot,dot_rot,neg_neg] using r
    · rw [defect_rot,defect_rot,neg_neg]
    · rw [shape_rot,shape_rot,neg_neg]
    · rw [free_rot,free_rot]

/-- The same relabeling preserves both the exact midpoint and
the end condition for an arbitrary field on short tuples. -/
theorem crossing (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (he : 0 < η) (hs : η < 1/4) :
    ∃ ε > (0:ℝ), ε ≤ 1 ∧ ∀ β ∈ Ioo (0:ℝ) ε, ∀ W : Four → ℂ, Continuous W →
      ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧
        (∀ q ∈ S, Short γ β η q ∧ q ∈ locus γ β W) ∧
        (∃ q ∈ S, defect q = 0) ∧ (∃ q ∈ S, Exit W q) := by
  obtain ⟨e,h,loc⟩ := RayShort.locate D he hs
  refine ⟨min e 1,lt_min h zero_lt_one,min_le_right _ _,?_⟩
  intro β hb W cw
  have i : β ∈ Ioo (0:ℝ) 1 := ⟨hb.1,hb.2.trans_le (min_le_right _ _)⟩
  have j : β ∈ Ioo (0:ℝ) e := ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩
  obtain ⟨P,cp,k⟩ := relabel D hb.1 hs (fun q hq r => loc β j q ⟨hq,r.2⟩)
  obtain ⟨S,sub,c,t,⟨a,ha,ea⟩,b,hb',exit⟩ := RayEscape.crossing D hn i (cw.comp cp)
  have info (q) (hq : q ∈ S) := k q (sub hq).1 (sub hq).2.1
  refine ⟨P '' S,c.image cp,t.image P cp.continuousOn,?_,
    ⟨P a,mem_image_of_mem P ha,(info a ha).2.2.2.1.trans ea⟩,
    P b,mem_image_of_mem P hb',?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨s,m,r,ed,_⟩ := info q hq
    obtain ⟨u,eu⟩ := (sub hq).2.2
    exact ⟨s,m,r,u,ed.trans eu⟩
  · obtain ⟨_,_,_,ed,eg,ef⟩ := info b hb'
    rcases exit with bad|eq|eq
    · exact Or.inl (fun f => bad (ef.mp f))
    · exact Or.inr (Or.inl (eg.trans eq))
    · exact Or.inr (Or.inr (ed.trans eq))

end SquarePeg.RayPatch
end
