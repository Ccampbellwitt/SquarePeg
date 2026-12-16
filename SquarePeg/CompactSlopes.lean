import SquarePeg.QuarterSector

/-!
# A closed interval of slopes on a connected set

The positive coordinate stays positive even after taking the closure
and restricting to the requested finite interval. There is no requirement
of path connectedness, and the same set realizes every intervening slope.
-/

noncomputable section
namespace SquarePeg.Quarter
open Set Exchange

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  {r : X → X} {x y : X → ℝ}

/-- Compact version of the half-plane sweep on any symmetric bounded interval. -/
theorem compact_slopes (hr : Continuous r) (hx : Continuous x) (hy : Continuous y)
    (rx : ∀ p, x (r p) = -x p) (ry : ∀ p, y (r p) = -y p)
    (nz : ∀ p, x p = 0 → y p ≠ 0) (b : ℝ) (hb : 0 < b) :
    ∃ W : Set X, IsCompact W ∧ IsConnected W ∧
      (∀ p ∈ W, 0 < x p ∧ |y p| ≤ b * x p) ∧
      ∀ t : ℝ, |t| ≤ b → ∃ p ∈ W, y p = t * x p := by
  obtain ⟨S,hc,pos,all⟩ := open_half hr hx hy rx ry nz
  let K := closure S
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp hc.closure
  have px (p : K) : 0 ≤ x p := closure_minimal
    (show S ⊆ {p | 0 ≤ x p} from fun p h => (pos p h).le)
    (isClosed_le continuous_const hx) p.property
  let f := fun p : K => y p / (b * x p + |y p|)
  have den (p : K) : 0 < b * x p + |y p| := by
    rcases (px p).eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (px p)) (abs_pos.mpr (nz p h.symm))
    · exact add_pos_of_pos_of_nonneg (mul_pos hb h) (abs_nonneg _)
  have hf : Continuous f := (hy.comp continuous_subtype_val).div
    ((continuous_const.mul (hx.comp continuous_subtype_val)).add
      (hy.comp continuous_subtype_val).abs) (fun p => (den p).ne')
  obtain ⟨u,hu,eu⟩ := all (-b)
  obtain ⟨v,hv,ev⟩ := all b
  let a : K := ⟨u,subset_closure hu⟩
  let d : K := ⟨v,subset_closure hv⟩
  have fa : f a ≤ -1/2 := by
    apply (div_le_iff₀ (den a)).mpr
    change y u ≤ -1/2 * (b*x u + |y u|)
    rw [eu,neg_mul,abs_neg,abs_of_pos (mul_pos hb (pos u hu))]
    linarith
  have fd : 1/2 ≤ f d := by
    apply (le_div_iff₀ (den d)).mpr
    change 1/2 * (b*x v + |y v|) ≤ y v
    rw [ev,abs_of_pos (mul_pos hb (pos v hv))]
    linarith
  obtain ⟨T,kt,ct,⟨l,hl,el⟩,⟨h,hh,eh⟩,inside⟩ :=
    strip_crossing hf (show (-1:ℝ)/2 < 1/2 by norm_num) a d fa fd
  have bounds (p) (hp : p ∈ T) : |y p.val| ≤ b * x p.val := by
    obtain ⟨lo,hi⟩ := inside p hp
    have e := (le_div_iff₀ (den p)).mp lo
    have g := (div_le_iff₀ (den p)).mp hi
    rcases le_total 0 (y p) with q|q
    · rw [abs_of_nonneg q] at g ⊢; linarith
    · rw [abs_of_nonpos q] at e ⊢; linarith
  have xp (p) (hp : p ∈ T) : 0 < x p.val := by
    apply lt_of_le_of_ne (px p)
    intro e
    have k := bounds p hp
    rw [← e,mul_zero] at k
    exact nz p e.symm (abs_nonpos_iff.mp k)
  refine ⟨Subtype.val '' T,kt.image continuous_subtype_val,
    ct.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨xp p hp,bounds p hp⟩
  intro t ht
  have lo := (div_eq_iff (den l).ne').mp el
  have hi := (div_eq_iff (den h).ne').mp eh
  have a₀ : -b*x l = y l := by linarith [neg_le_abs (y l),bounds l hl]
  have a₁ : b*x h = y h := by linarith [le_abs_self (y h),bounds h hh]
  let g := fun p : K => y p - t * x p
  have cg : Continuous g := (hy.comp continuous_subtype_val).sub
    (continuous_const.mul (hx.comp continuous_subtype_val))
  obtain ⟨lo',hi'⟩ := abs_le.mp ht
  have low : g l ≤ 0 := sub_nonpos.mpr
    (a₀.symm.trans_le (mul_le_mul_of_nonneg_right lo' (xp l hl).le))
  have high : 0 ≤ g h := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right hi' (xp h hh).le).trans_eq a₁)
  obtain ⟨p,hp,e⟩ := ct.isPreconnected.intermediate_value hl hh cg.continuousOn
    (show (0:ℝ) ∈ Icc (g l) (g h) from ⟨low,high⟩)
  exact ⟨p,⟨p,hp,rfl⟩,sub_eq_zero.mp e⟩

end SquarePeg.Quarter
