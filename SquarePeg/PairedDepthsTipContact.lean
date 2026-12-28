import SquarePeg.PairedDepthsTipSigns

/-! # Contacts of the auxiliary lower graph and the rotated square test -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O E : ℂ} {d : Circle} {f g : ℝ → ℝ}
  {L a b S T : ℝ}


theorem vertical_mem (h : b ∈ Ioc 0 L) : ((0:ℝ),b) ∈ chart L :=
  ⟨⟨le_rfl,(h.1.trans_le h.2).le⟩,⟨h.1.le,h.2⟩,by simpa using h.1⟩

theorem horizontal_mem (h : a ∈ Ioc 0 L) : (a,(0:ℝ)) ∈ chart L :=
  ⟨⟨h.1.le,h.2⟩,⟨le_rfl,(h.1.trans_le h.2).le⟩,by simpa using h.1⟩

theorem Patch.field_real (p : Patch γ ρ d E f g L) (c : (a,b) ∈ chart L) :
    (field ρ d E f g a b).re < 0 ↔
      0 < b-(f a+g b) ∧ 0 < (lowerTest f g a b).re ∧ (rotOuter f g a b).re < 0 := by
  obtain ⟨_,_,x,w⟩ := p.tip_bounds c
  rw [field_re,neg_lt_zero,p.inner _ _ x w,lower_re,rot_re]
  unfold rightChange
  constructor
  · rintro ⟨h,i,j⟩
    exact ⟨h,by linarith only [i],by linarith only [j]⟩
  rintro ⟨h,i,j⟩
  exact ⟨h,by linarith only [i],by linarith only [j]⟩

theorem field_im_zero (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (c : (a,b) ∈ chart L) :
    (field ρ d E f g a b).im = 0 ↔
      0 ≤ a-(f a+g b) ∧
      ((rotOuter f g a b).im = 0 ∨ -f a+(b-a) = g (a-(f a+g b))) := by
  obtain ⟨r,y,_⟩ := p.tip_bounds c
  rw [field_im,s.bd,p.zero _ _ r y,rot_im]
  unfold leftChange
  exact and_congr_right' (or_congr ⟨fun h => by linarith,fun h => by linarith⟩ Iff.rfl)

theorem field_real_zero (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (c : (a,b) ∈ chart L) :
    (field ρ d E f g a b).re = 0 ↔
      0 ≤ b-(f a+g b) ∧
      ((lowerTest f g a b).re = 0 ∨ (rotOuter f g a b).re = 0) := by
  obtain ⟨_,_,x,w⟩ := p.tip_bounds c
  rw [field_re,neg_eq_zero,s.bd,p.zero _ _ x w,lower_re,rot_re]
  unfold rightChange
  exact and_congr_right' (or_congr
    ⟨fun h => by linarith,fun h => by linarith⟩
    ⟨fun h => by linarith,fun h => by linarith⟩)

theorem field_im_neg (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (c : (a,b) ∈ chart L) (y : -f a+(b-a) < 0) :
    (field ρ d E f g a b).im < 0 ↔ (rotOuter f g a b).im < 0 := by
  have eq := field_im_zero s p c
  obtain ⟨r,n,_⟩ := p.tip_bounds c
  have pos : 0 < (field ρ d E f g a b).im ↔
      0 < a-(f a+g b) ∧ -f (a-(f a+g b)) < -f a+(b-a) ∧
      -f a+(b-a) < g (a-(f a+g b)) := by rw [field_im,p.inner _ _ r n]
  have g0 := nonnegative_height p.right (a-(f a+g b))
  constructor
  · intro h
    by_contra! u
    have rp : 0 < a-(f a+g b) := by
      by_contra! v
      rw [rot_im,leftChange,p.left.1 _ v] at u
      linarith only [u,y]
    rcases u.eq_or_lt with e|l
    · exact h.ne (eq.mpr ⟨rp.le,Or.inl e.symm⟩)
    rw [rot_im,leftChange] at l
    exact (not_le.mpr h) (pos.mpr ⟨rp,by linarith only [l],y.trans_le g0⟩).le
  intro h
  rcases lt_trichotomy (field ρ d E f g a b).im 0 with lt|e|gt
  · exact lt
  · rcases (eq.mp e).2 with u|u
    · exact (h.ne u).elim
    linarith only [u,y,g0]
  rw [rot_im,leftChange] at h
  linarith only [h,(pos.mp gt).2.1]

theorem inner_contact (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (c : (a,b) ∈ chart L) (u : (rotOuter f g a b).im = 0)
    (v : (rotOuter f g a b).re ≤ 0) :
    0 < b-(f a+g b) ∧ (field ρ d E f g a b).im = 0 ∧
    (lowerTest f g a b).re ≠ 0 ∧ (rotOuter f g a b).re ≠ 0 := by
  have z := u
  rw [rot_im,neg_eq_zero] at z
  have h := genuine_negative p.left p.right (chart_positive p.left p.right c) z.le
    (by simpa only [rot_re] using v)
  obtain ⟨l,r⟩ := lt_min_iff.mp h
  have y := (field_im_zero s p c).mpr ⟨sub_nonneg.mpr l.le,Or.inl u⟩
  have x := sub_pos.mpr r
  have bad (k : (lowerTest f g a b).re = 0 ∨ (rotOuter f g a b).re = 0) :=
    field_nonzero s p _ c (Complex.ext ((field_real_zero s p c).mpr ⟨x.le,k⟩) y)
  exact ⟨x,y,fun e => bad (.inl e),fun e => bad (.inr e)⟩

theorem lower_nonzero (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (q : ℝ × ℝ) (c : q ∈ chart L) : lowerTest f g q.1 q.2 ≠ 0 := by
  obtain ⟨a,b⟩ := q
  intro eq
  have re : (lowerTest f g a b).re = 0 := congrArg Complex.re eq
  have im : (rotOuter f g a b).im = 0 := (lower_im f g a b).symm.trans (congrArg Complex.im eq)
  apply (inner_contact s p c im _).2.2.1 re
  rw [rot_re,rightChange]
  rw [lower_re] at re
  linarith only [re,nonnegative_height p.left (b-(f a+g b)),
    nonnegative_height p.right (b-(f a+g b))]

theorem tip_outer_nonzero (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (q : ℝ × ℝ) (c : q ∈ chart L) : outerVector f g q.1 q.2 ≠ 0 := by
  intro eq
  have z : rotOuter f g q.1 q.2 = 0 := by rw [rotOuter,eq,clockwise,mul_zero]
  have i : (rotOuter f g q.1 q.2).im = 0 := congrArg Complex.im z
  have r : (rotOuter f g q.1 q.2).re = 0 := congrArg Complex.re z
  exact (inner_contact s p c i r.le).2.2.2 r

end SquarePeg.ArcReturn.PairedDepths.Localization
end
