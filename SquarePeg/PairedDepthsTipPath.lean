import SquarePeg.PairedDepthsTipBranch
import SquarePeg.PairedDepthsTipRow

/-! # Principal branches at the two records -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O E : ℂ} {d : Circle} {f g : ℝ → ℝ}
  {L a b S T : ℝ}

def rotatedBranch (p : Patch γ ρ d E f g L) (w : IndexedLift (outerVector f g) L 0) :
    TipBranch (rotOuter f g) L where
  angle q := w.angle q - π/2
  cont := w.continuous.sub continuousOn_const
  field_cont := clockwise_cont.comp (outer_continuous p.cf p.cg)
  lift _ h := clockwise_lift (w.nonzero _ h) (w.lift _ h)

theorem rotated_vertical (p : Patch γ ρ d E f g L) (w : IndexedLift (outerVector f g) L 0)
    (h : b ∈ Ioc 0 L) : (rotatedBranch p w).Principal (0,b) := by
  apply TipBranch.of_range _ (vertical_mem h)
  change w.angle (0,b) - π/2 ∈ Ioc (-π) π
  have r := w.vertical _ h
  exact ⟨by linarith only [r.1,pi_pos],by linarith only [r.2,pi_pos]⟩

theorem rotated_horizontal (p : Patch γ ρ d E f g L) (w : IndexedLift (outerVector f g) L 0)
    (h : a ∈ Ioc 0 L) : (rotatedBranch p w).Principal (a,0) := by
  apply TipBranch.of_range _ (horizontal_mem h)
  change w.angle (a,0) - π/2 ∈ Ioc (-π) π
  have r := w.horizontal _ h
  simp only [Int.cast_zero,zero_mul,zero_sub] at r
  exact ⟨by linarith only [r.1,pi_pos],by linarith only [r.2,pi_pos]⟩

theorem principal_vertical {V : ℝ → ℝ → ℂ} (u : TipBranch V L) (h : u.Principal (0,L))
    (pos : ∀ z ∈ Ioc 0 L, 0 < (V 0 z).re) (hb : b ∈ Ioc 0 L) :
    u.Principal (0,b) :=
  u.transport (I := Ioc 0 L) isPreconnected_Ioc (fun z => (0,z)) (continuous_const.prodMk continuous_id)
    (fun _ hz => vertical_mem hz) (fun z hz => Complex.mem_slitPlane_iff.mpr (.inl (pos z hz)))
    ⟨hb.1.trans_le hb.2,le_rfl⟩ hb h

theorem lower_pos (p : Patch γ ρ d E f g L) (h : 0 < b) (l : a ≤ b) :
    0 < (lowerTest f g a b).re := by
  rw [lower_re]
  linarith only [(p.right.2 _ h).1,l,nonnegative_height p.left (b-(f a+g b))]

theorem row_mem (ha : a ∈ Icc 0 S) (hb : b ∈ Ioc 0 S) (hs : S ∈ Ioc 0 L) :
    (a,b) ∈ chart L :=
  ⟨⟨ha.1,ha.2.trans hs.2⟩,⟨hb.1.le,hb.2.trans hs.2⟩,add_pos_of_nonneg_of_pos ha.1 hb.1⟩

theorem col_mem (hs : S ∈ Ioc 0 L) (hb : b ∈ Icc 0 S) :
    (S,b) ∈ chart L :=
  ⟨⟨hs.1.le,hs.2⟩,⟨hb.1,hb.2.trans hs.2⟩,add_pos_of_pos_of_nonneg hs.1 hb.1⟩

/-- Cross above the diagonal, then descend the column of a left record.
This gives control of the auxiliary correction down to the bottom axis. -/
theorem lower_record (p : Patch γ ρ d E f g L) (x : TipBranch (lowerTest f g) L)
    (h : x.Principal (0,L)) (hs : S ∈ Ioc 0 L) (r : RecordAt f S)
    (ht : T ∈ Icc 0 S) : x.Principal (S,T) := by
  have v := principal_vertical x h (fun _ hy => lower_pos p hy.1 hy.1.le) hs
  have k : x.Principal (S,S) :=
    x.transport (I := Icc 0 S) isPreconnected_Icc (fun z => (z,S)) (continuous_id.prodMk continuous_const)
      (fun _ hz => row_mem hz ⟨hs.1,le_rfl⟩ hs)
      (fun _ hz => Complex.mem_slitPlane_iff.mpr (.inl (lower_pos p hs.1 hz.2)))
      (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) v
  refine x.transport (I := Icc 0 S) isPreconnected_Icc (fun z => (S,z)) (continuous_const.prodMk continuous_id)
    (fun _ hz => col_mem hs hz) ?_ (right_mem_Icc.mpr hs.1.le) ht k
  intro z hz
  change lowerTest f g S z ∈ Complex.slitPlane
  rcases hz.2.eq_or_lt with e|l
  · rw [e]
    exact Complex.mem_slitPlane_iff.mpr (.inl (lower_pos p hs.1 le_rfl))
  exact Complex.mem_slitPlane_iff.mpr (.inr
    ((lower_im f g S z).trans_lt (record_lower p r (col_mem hs hz) l)).ne)

theorem rotated_record (p : Patch γ ρ d E f g L) (w : IndexedLift (outerVector f g) L 0)
    (hs : S ∈ Ioc 0 L) (r : RecordAt f S) (ht : T ∈ Ioo 0 S) :
    (rotatedBranch p w).Principal (S,T) :=
  (rotatedBranch p w).transport (I := Icc 0 T) isPreconnected_Icc
    (fun z => (S,z)) (continuous_const.prodMk continuous_id)
    (fun _ hz => col_mem hs ⟨hz.1,hz.2.trans ht.2.le⟩)
    (fun _ hz => Complex.mem_slitPlane_iff.mpr (.inr
      (record_lower p r (col_mem hs ⟨hz.1,hz.2.trans ht.2.le⟩) (hz.2.trans_lt ht.2)).ne))
    (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) (rotated_horizontal p w hs)

theorem field_descend (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (u : TipBranch (field ρ d E f g) L) (hs : S ∈ Ioc 0 L) (r : RecordAt f S)
    (ht : T ∈ Ioo 0 S) (k : u.Principal (S,T)) : u.Principal (S,0) := by
  refine u.transport (I := Icc 0 T) isPreconnected_Icc
    (fun z => (S,z)) (continuous_const.prodMk continuous_id)
    (fun _ hz => col_mem hs ⟨hz.1,hz.2.trans ht.2.le⟩) ?_
    (right_mem_Icc.mpr ht.1.le) (left_mem_Icc.mpr ht.1.le) k
  intro z hz
  have c : (S,z) ∈ chart L := col_mem hs ⟨hz.1,hz.2.trans ht.2.le⟩
  have neg : -f S + (z-S) < 0 := by linarith only [nonnegative_height p.left S,hz.2,ht.2]
  exact Complex.mem_slitPlane_iff.mpr (.inr
    ((field_im_neg s p c neg).mpr (record_lower p r c (hz.2.trans_lt ht.2))).ne)

end SquarePeg.ArcReturn.PairedDepths.Localization
end
