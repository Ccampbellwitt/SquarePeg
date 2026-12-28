import SquarePeg.PairedDepthsTipContact
import SquarePeg.PairedDepthsTipJump

/-! # Signs on the two axes and along the two record cuts -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence Filter Topology

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O E : ℂ} {d : Circle} {f g : ℝ → ℝ}
  {L a b S T : ℝ}


theorem field_vertical (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (h : b ∈ Ioc 0 L) :
    0 < (field ρ d E f g 0 b).re ∧ (field ρ d E f g 0 b).im < 0 := by
  have c := vertical_mem h
  have r : 0 < (rotOuter f g 0 b).re := by
    rw [rotOuter,clockwise_re]
    exact ((outer_signs p.left p.right L).vertical b h).2
  have x : 0 < (lowerTest f g 0 b).re := by
    rw [lower_re]
    linarith only [h.1,nonnegative_height p.right b,
      nonnegative_height p.left (b-(f 0+g b))]
  have n := chart_positive p.left p.right c
  constructor
  · refine lt_of_le_of_ne (not_lt.mp fun u => ?_) (fun e => ?_)
    · exact not_le.mpr (p.field_real c |>.mp u).2.2 r.le
    exact ((field_real_zero s p c).mp e.symm).2.elim x.ne' r.ne'
  rw [field_im]
  obtain ⟨a,y,_⟩ := p.tip_bounds c
  have lt : 0-(f 0+g b) < 0 := by linarith only [n]
  refine lt_of_le_of_ne (not_lt.mp fun u => ?_) (fun e => ?_)
  · exact (not_le.mpr lt) ((p.inner _ _ a y).mp u).1.le
  exact (not_le.mpr lt) ((p.zero _ _ a y).mp ((s.bd _).mp e)).1

theorem field_horizontal (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (h : a ∈ Ioc 0 L) :
    0 < (field ρ d E f g a 0).re ∧ (field ρ d E f g a 0).im < 0 := by
  have c := horizontal_mem h
  have n := chart_positive p.left p.right c
  have lt : 0-(f a+g 0) < 0 := by linarith only [n]
  constructor
  · refine lt_of_le_of_ne (not_lt.mp fun u => ?_) (fun e => ?_)
    · exact not_le.mpr lt ((p.field_real c).mp u).1.le
    exact not_le.mpr lt ((field_real_zero s p c).mp e.symm).1
  apply (field_im_neg s p c (by linarith only [h.1,nonnegative_height p.left a])).mpr
  exact (clockwise_im (outerVector f g a 0)).trans_lt
    (neg_lt_zero.mpr ((outer_signs p.left p.right L).horizontal a h).1)

theorem record_lower (p : Patch γ ρ d E f g L) (r : RecordAt f S)
    (c : (S,b) ∈ chart L) (l : b < S) : (rotOuter f g S b).im < 0 := by
  have h := chart_positive p.left p.right c
  have m : f (S-(f S+g b)) ≤ f S := by
    rcases le_or_gt (S-(f S+g b)) 0 with n|u
    · rw [p.left.1 _ n]
      exact nonnegative_height p.left _
    exact r _ ⟨u.le,sub_le_self _ h.le⟩
  rw [rot_im,leftChange]
  linarith only [m,l]

private theorem row_cut (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (r : RecordAt g T) (mem : ∀ u ∈ Icc 0 S, (u,T) ∈ chart L)
    (ha : a ∈ Icc 0 S) (l : (field ρ d E f g a T).re < 0)
    (y : (field ρ d E f g a T).im = 0) :
    (rotOuter f g a T).re < 0 ∧ (rotOuter f g a T).im = 0 ∧ 0 < (lowerTest f g a T).re ∧
      ∀ᶠ u in 𝓝[Icc 0 S] a, (rotOuter f g u T).im < 0 ↔ (field ρ d E f g u T).im < 0 := by
  have c := mem a ha
  obtain ⟨x,u,v⟩ := (p.field_real c).mp l
  have h := chart_positive p.left p.right c
  have gT := r _ ⟨x.le,sub_le_self _ h.le⟩
  have neg : -f a+(T-a) < 0 := by
    rw [rot_re,rightChange] at v
    linarith only [gT,v,nonnegative_height p.left a]
  have z := ((field_im_zero s p c).mp y).2.resolve_right
    (neg.trans_le (nonnegative_height p.right _)).ne
  refine ⟨v,z,u,?_⟩
  have cf := p.cf
  have ch : Continuous (fun u => -f u+(T-u)) := by fun_prop
  filter_upwards [self_mem_nhdsWithin,
    (ch.continuousAt.eventually (gt_mem_nhds neg)).filter_mono nhdsWithin_le_nhds]
    with u hu ne
  exact (field_im_neg s p (mem u hu) ne).symm

private theorem row_cont {V : ℝ → ℝ → ℂ} (v : Continuous (Function.uncurry V)) (t : ℝ) :
    Continuous (fun a => V a t) :=
  v.comp (continuous_id.prodMk continuous_const)

private theorem rot_cont (p : Patch γ ρ d E f g L) :
    Continuous (Function.uncurry (rotOuter f g)) :=
  clockwise_cont.comp (outer_continuous p.cf p.cg)

private theorem rot_ne (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (c : (a,b) ∈ chart L) : rotOuter f g a b ≠ 0 :=
  clockwise_ne (tip_outer_nonzero s p (a,b) c)

private theorem order_re (p : Patch γ ρ d E f g L) (a T : ℝ) :
    (rotOuter f g a T).re ≤ (lowerTest f g a T).re := by
  rw [rot_re,rightChange,lower_re]
  linarith only [nonnegative_height p.left (T-(f a+g T)),
    nonnegative_height p.right (T-(f a+g T))]

theorem record_row (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (hs : S ∈ Ioc 0 L) (ht : T ∈ Ioc 0 S) (r : RecordAt g T) :
    ContinuousOn (fun a => Complex.arg (rotOuter f g a T) -
      Complex.arg (field ρ d E f g a T) - Complex.arg (lowerTest f g a T)) (Icc 0 S) := by
  have mem (a : ℝ) (ha : a ∈ Icc 0 S) : (a,T) ∈ chart L :=
    ⟨⟨ha.1,ha.2.trans hs.2⟩,⟨ht.1.le,ht.2.trans hs.2⟩,add_pos_of_nonneg_of_pos ha.1 ht.1⟩
  intro a ha
  have c := mem a ha
  refine arg_split_cont (a := a) (I := Icc 0 S) (V := fun u => rotOuter f g u T)
    (W := fun u => field ρ d E f g u T) (X := fun u => lowerTest f g u T)
    (row_cont (rot_cont p) T) (row_cont (field_cont s p) T) (row_cont (lower_cont p) T)
    (rot_ne s p c) (field_nonzero s p (a,T) c) (lower_nonzero s p (a,T) c)
    ha (order_re p a T) (fun u => lower_im f g u T) (row_cut s p r mem ha) ?_
  intro l i b
  obtain ⟨x,y,_⟩ := inner_contact s p c i l.le
  exact ⟨(p.field_real c).mpr ⟨x,b,l⟩,y⟩

end SquarePeg.ArcReturn.PairedDepths.Localization
end
