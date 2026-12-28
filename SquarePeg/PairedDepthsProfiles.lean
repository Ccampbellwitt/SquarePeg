import SquarePeg.PairedDepthsSlices
import SquarePeg.DropIntegral

/-!
# Transport to the profile steps on this very pair of graphs

There is no identification of a stationary parameter of a separate
sweep with this tip. We construct the steps from the outer lift.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set ProfileSteps ProfilePeaks
open scoped unitInterval

variable {f g : ℝ → ℝ} {L s t h a b : ℝ} {θ : I}

def traceArm (f : ℝ → ℝ) (L : ℝ) : Set Point := (fun s => (s,f s)) '' Icc 0 L

theorem compact_arm (cf : Continuous f) (L : ℝ) : IsCompact (traceArm f L) :=
  isCompact_Icc.image (continuous_id.prodMk cf)

theorem arm_positive (hf : InCone f) {u : Point} (e : u ∈ traceArm f L)
    (v : 0 < u.2) : 0 < u.1 := by
  obtain ⟨x,_,rfl⟩ := e
  exact lt_of_not_ge fun h => v.ne' (hf.1 x h)

theorem paired_steps (hf : InCone f) (hg : InCone g)
    (d : Genuine f g L s t h) (e : AtShares f g s t h θ 0) :
    Step (s,f s) (s-h,f (s-h)) (t-h,g (t-h)) (t,g t) ∧
    Step (t,g t) (t-h,g (t-h)) (s-h,f (s-h)) (s,f s) := by
  obtain ⟨a,b,j⟩ := profile_share d e
  have rp := sub_pos.mpr (d.depth.trans_le (min_le_left _ _))
  have xp := sub_pos.mpr (d.depth.trans_le (min_le_right _ _))
  unfold leftChange at a
  unfold rightChange at b
  refine ⟨⟨rp,xp,(hf.2 _ rp).1,(hg.2 _ (by linarith [d.pos] : 0 < t)).1,?_,?_,?_,?_⟩,
    ⟨xp,rp,(hg.2 _ xp).1,(hf.2 _ (by linarith [d.pos] : 0 < s)).1,?_,?_,?_,?_⟩⟩
  all_goals dsimp only; linarith only [a,b,j]

theorem left_anchor (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (hb : b ∈ Ioc 0 L) (rb : RecordAt g b) (hs : s ∈ Ioc 0 b) :
    ∃ K : Set (Icc 0 b × I), ContactFamily f g L (fun _ => s) Subtype.val K := by
  haveI : PreconnectedSpace (Icc 0 b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  apply contact_family w hf hg cf cg continuous_const continuous_subtype_val
    (a := ⟨0,left_mem_Icc.mpr hb.1.le⟩) (b := ⟨b,right_mem_Icc.mpr hb.1.le⟩) _ hs.1 hb.1
  · intro h hn
    change 0 ≤ leftChange f s 0 h
    unfold leftChange
    rcases le_or_gt (s-h) 0 with n|p
    · linarith [hf.1 _ n,hs.1,nonnegative_height hf s]
    linarith [(hf.2 _ p).2,nonnegative_height hf s]
  · exact fun _ e => past_right hg rb hs.2 e
  intro x
  exact ⟨⟨hs.1.le,hs.2.trans hb.2⟩,⟨x.property.1,x.property.2.trans hb.2⟩,
    add_pos_of_pos_of_nonneg hs.1 x.property.1⟩

theorem right_anchor (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (ha : a ∈ Ioc 0 L) (ra : RecordAt f a) (ht : t ∈ Ioc 0 a) :
    ∃ K : Set (Icc 0 a × I), ContactFamily f g L Subtype.val (fun _ => t) K := by
  haveI : PreconnectedSpace (Icc 0 a) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  apply contact_family w hf hg cf cg continuous_subtype_val continuous_const
    (a := ⟨a,right_mem_Icc.mpr ha.1.le⟩) (b := ⟨0,left_mem_Icc.mpr ha.1.le⟩) _ ha.1 ht.1
  · exact fun _ e => past_left hf ra ht.2 e
  · intro h hn
    change 0 ≤ rightChange g 0 t h
    unfold rightChange
    rcases le_or_gt (t-h) 0 with n|p
    · linarith [hg.1 _ n,ht.1,nonnegative_height hg t]
    linarith [(hg.2 _ p).2,nonnegative_height hg t]
  intro x
  exact ⟨⟨x.property.1,x.property.2.trans ha.2⟩,⟨ht.1.le,ht.2.trans ha.2⟩,
    add_pos_of_nonneg_of_pos x.property.1 ht.1⟩

theorem arm_marks (d : Genuine f g L s t h) :
    (s,f s) ∈ traceArm f L ∧ (s-h,f (s-h)) ∈ traceArm f L ∧
    (t-h,g (t-h)) ∈ traceArm g L ∧ (t,g t) ∈ traceArm g L := by
  obtain ⟨sh,th⟩ := lt_min_iff.mp d.depth
  have m := d.pos.le
  exact ⟨⟨s,d.box.1,rfl⟩,⟨s-h,⟨sub_nonneg.mpr sh.le,
    (sub_le_self s m).trans d.box.1.2⟩,rfl⟩,⟨t-h,⟨sub_nonneg.mpr th.le,
    (sub_le_self t m).trans d.box.2.1.2⟩,rfl⟩,⟨t,d.box.2.1,rfl⟩⟩

/-- Each opposite record supplies the whole preceding interval of
fixed-anchor steps. -/
theorem leads_left (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (hb : b ∈ Ioc 0 L) (rb : RecordAt g b) :
    Leads (traceArm f L) (traceArm g L) b := by
  refine ⟨compact_arm cf _,fun _ e => arm_positive hf e,?_⟩
  rintro _ ⟨s,hs,rfl⟩ sb pos
  have sp := arm_positive hf (u := (s,f s)) (L := L) ⟨s,hs,rfl⟩ pos
  obtain ⟨K,d⟩ := left_anchor w hf hg cf cg hb rb (s := s) ⟨sp,sb⟩
  obtain ⟨p,hp,e⟩ := d.hit 0 0
  have v := d.genuine p hp
  obtain ⟨_,l,r,o'⟩ := arm_marks v
  exact ⟨_,l,_,r,_,o',(paired_steps hf hg v e).1⟩

theorem leads_right (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (ha : a ∈ Ioc 0 L) (ra : RecordAt f a) :
    Leads (traceArm g L) (traceArm f L) a := by
  refine ⟨compact_arm cg _,fun _ e => arm_positive hg e,?_⟩
  rintro _ ⟨t,ht,rfl⟩ ta pos
  have tp := arm_positive hg (u := (t,g t)) (L := L) ⟨t,ht,rfl⟩ pos
  obtain ⟨K,d⟩ := right_anchor w hf hg cf cg ha ra (t := t) ⟨tp,ta⟩
  obtain ⟨p,hp,e⟩ := d.hit 1 0
  have v := d.genuine p hp
  obtain ⟨o',l,r,_⟩ := arm_marks v
  exact ⟨_,r,_,l,_,o',(paired_steps hf hg v e).2⟩

theorem paired_leads (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g) (lp : 0 < L) :
    ∃ R ∈ Ioc 0 L, Leads (traceArm f L) (traceArm g L) R ∧
      Leads (traceArm g L) (traceArm f L) R := by
  obtain ⟨a,ha,ra⟩ := cone_record hf cf lp
  obtain ⟨b,hb,rb⟩ := cone_record hg cg lp
  have l := leads_left w hf hg cf cg hb rb
  have r := leads_right w hf hg cf cg ha ra
  exact ⟨min a b,⟨lt_min ha.1 hb.1,(min_le_left a b).trans ha.2⟩,
    ⟨l.compact,l.pos,fun y hy e => l.next y hy (e.trans (min_le_right _ _))⟩,
    ⟨r.compact,r.pos,fun y hy e => r.next y hy (e.trans (min_le_left _ _))⟩⟩

/-- Peak and drop tests apply on the same chart for all small scales. -/
theorem profile_tests (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g) (lp : 0 < L) :
    ∃ R ∈ Ioc 0 L, ∀ X ∈ Ioc 0 R,
      ¬ PeakSquare.Violation (traceArm f L) (traceArm g L) X ∧
      ¬ PeakSquare.Violation (traceArm g L) (traceArm f L) X ∧
      ∀ P Q, Cap (traceArm f L) X P → Cap (traceArm g L) X Q →
      ∀ z ∈ Ioc 0 X,
        f z ^ 2 + Q * f z < 2 * Q * z ∧
        g z ^ 2 + P * g z < 2 * P * z ∧
        f z ^ 2 < 2 * DropIntegral.total (traceArm g L) (X+P) (X+P) ∧
        g z ^ 2 < 2 * DropIntegral.total (traceArm f L) (X+Q) (X+Q) := by
  obtain ⟨R,hR,l,r⟩ := paired_leads w hf hg cf cg lp
  refine ⟨R,hR,fun X hX => ⟨PeakSquare.valid l hX.2,PeakSquare.valid r hX.2,?_⟩⟩
  intro P Q cp cq z hz
  have zL : z ∈ Icc 0 L := ⟨hz.1.le,hz.2.trans (hX.2.trans hR.2)⟩
  have u : (z,f z) ∈ traceArm f L := ⟨z,zL,rfl⟩
  have v : (z,g z) ∈ traceArm g L := ⟨z,zL,rfl⟩
  have hp := (hf.2 z hz.1).1
  have gp := (hg.2 z hz.1).1
  exact ⟨quadratic l hX.2 cq _ u hz.2 hp,quadratic r hX.2 cp _ v hz.2 gp,
    DropIntegral.bound l r.compact hX.2 cp u hz.2 hp,
    DropIntegral.bound r l.compact hX.2 cq v hz.2 gp⟩

end SquarePeg.ArcReturn.PairedDepths
end
