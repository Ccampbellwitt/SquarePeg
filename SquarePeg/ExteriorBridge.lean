import SquarePeg.ExteriorThreshold
import SquarePeg.EmbeddedPinch

/-!
# A genuine same-level pinch with an exterior return

On the boundary the two charts for the marked chord differ by
one turn precisely on the gap arc. A negative excursion across a
half-integer therefore has one endpoint on each marked arc. The
parent family forbids different contact levels across this excursion.
-/

noncomputable section
namespace SquarePeg.ExteriorBridge
open Set Real SidePasting Mirror Transport AlignedIncidence Encounter
  PocketContactOrder PhaseHeightChart PredictionCrossing CommonWinding
  ExteriorThreshold
open scoped ComplexConjugate

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ} {T : Set Triple}
  {x y p q : ℝ}

def outerPhase (A : Reading) (k : Sectors A.γ) (z : ℂ) :=
  k.k.χ z (A.γ A.r) - k.k.χ z (A.γ A.c)

private theorem avoids (A : Reading) (t : ℝ) :
    segPoint A t ≠ A.γ A.r ∧ segPoint A t ≠ A.γ A.c ∧
      ¬ Inside (A.γ A.r) (A.γ A.c) (segPoint A t) := by
  rw [A.data.atR,A.data.atC]
  exact avoid A t

theorem outer_no_half (h : k.ρ (segPoint A x) ≤ 0) (n : ℤ) :
    outerPhase A k (segPoint A x) ≠ 1/2+n := by
  let Z := segPoint A x
  let t := Complex.arg (k.k.α Z : ℂ) / (2*π)
  have et : Circle.exp (2*π*t) = k.k.α Z := by
    rw [show 2*π*t = Complex.arg (k.k.α Z : ℂ) from
      mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0),Circle.exp_arg]
  have spin (r : ℝ) (hne : Z ≠ A.γ r) :
      Spin (A.γ r - Z) (k.k.χ Z (A.γ r) + t) := by
    apply Spin.of_bearing
    rw [mul_add,Circle.exp_add,et,k.k.lift Z (k.outside Z h) r hne,div_mul_cancel]
  obtain ⟨hr,hc,hi⟩ := avoids A x
  intro eq
  apply hi
  apply inside_of_half hr hc (n := n)
  have e : cross (A.γ A.r) (A.γ A.c) Z =
      (A.γ A.r - Z) * conj (A.γ A.c - Z) := by
    unfold cross
    rw [← neg_sub Z (A.γ A.r),← neg_sub Z (A.γ A.c),map_neg,neg_mul_neg]
  have hh : (1/2 : ℝ) + n =
      (k.k.χ Z (A.γ A.r) + t) + -(k.k.χ Z (A.γ A.c) + t) := by
    rw [← eq]
    unfold outerPhase Z
    ring
  rw [hh]
  exact e.symm ▸ (spin A.r hr).mul (spin A.c hc).star

private theorem outer_no_cross (e : x < y)
    (hx : k.ρ (segPoint A x) = 0) (hy : k.ρ (segPoint A y) = 0)
    (neg : ∀ t ∈ Ioo x y, k.ρ (segPoint A t) < 0) (n : ℤ) :
    ¬ ((outerPhase A k (segPoint A x) < 1/2 + n ∧ 1/2 + n < outerPhase A k (segPoint A y)) ∨
       (outerPhase A k (segPoint A y) < 1/2 + n ∧ 1/2 + n < outerPhase A k (segPoint A x))) := by
  have he (t : ℝ) (ht : t ∈ Icc x y) : k.ρ (segPoint A t) ≤ 0 := by
    rcases ht.1.eq_or_lt with rfl|htx
    · exact hx.le
    rcases ht.2.eq_or_lt with rfl|hty
    · exact hy.le
    exact (neg t ⟨htx,hty⟩).le
  have c (r : ℝ) (ne : ∀ t : ℝ, segPoint A t ≠ A.γ r) :
      ContinuousOn (fun t => k.k.χ (segPoint A t) (A.γ r)) (Icc x y) :=
    k.k.cont.comp (continuous_segPoint.prodMk continuous_const).continuousOn
      (fun t ht => ⟨k.outside _ (he t ht),mem_range_self _,ne t⟩)
  have co : ContinuousOn (fun t => outerPhase A k (segPoint A t)) (Icc x y) :=
    (c A.r (fun t => (avoids A t).1)).sub (c A.c (fun t => (avoids A t).2.1))
  rintro (⟨l,r⟩|⟨l,r⟩)
  · obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc e.le co ⟨l.le,r.le⟩
    exact outer_no_half (he t ht) n ht'
  · obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' e.le co ⟨l.le,r.le⟩
    exact outer_no_half (he t ht) n ht'

/-- Away from the marked points the jump is exactly the negative
indicator of the gap (r,c) on the parameter circle. -/
theorem contact_jump (u : UnitPair A k b s d T) (hx : k.ρ (segPoint A x) = 0) :
    (∃ t ∈ Ioo A.r A.c, A.γ t = segPoint A x ∧
      chordPhase k A.r A.c (segPoint A x) = outerPhase A k (segPoint A x) - 1) ∨
    (∃ t ∈ Ioo A.c (A.r+1), A.γ t = segPoint A x ∧
      chordPhase k A.r A.c (segPoint A x) = outerPhase A k (segPoint A x)) := by
  obtain ⟨v,hv⟩ := (k.boundary _).mp hx
  let t := A.r + Int.fract (v-A.r)
  have ht : A.γ t = segPoint A x := by
    rw [show t = v - (⌊v-A.r⌋:ℝ) by unfold t Int.fract; ring,
      u.calibrated.int_period,hv]
  obtain ⟨hr,hc,_⟩ := avoids A x
  rw [← ht] at hr hc
  have l : A.r < t := lt_of_le_of_ne (le_add_of_nonneg_right (Int.fract_nonneg _))
    (fun e => hr (congrArg A.γ e.symm))
  have r : t < A.r + 1 := by
    unfold t
    linarith [Int.fract_lt_one (v-A.r)]
  have k₁ := u.calibrated.forward (v := t) (u := A.r) (by linarith) (by linarith)
  unfold gap at k₁
  have eq : chordPhase k A.r A.c (segPoint A x) =
      (k.k.χ (A.γ A.r) (A.γ t) + A.r) - (k.k.χ (A.γ A.c) (A.γ t) + A.c) := by
    rw [← ht,chordPhase,
      k.agree _ (mem_range_self A.r) _ (mem_range_self t) hr.symm,
      k.agree _ (mem_range_self A.c) _ (mem_range_self t) hc.symm]
  have ac := A.data.rc
  have ca := u.axes.2.2
  have cs := u.cs
  have db := u.axes.1
  have br := u.br
  rcases lt_or_gt_of_ne (show t ≠ A.c from fun e => hc (congrArg A.γ e)) with h|h
  · have k₂ := u.calibrated.reverse (v := A.c) (u := t) (by linarith) (by linarith)
    unfold gap at k₂
    refine Or.inl ⟨t,⟨l,h⟩,ht,?_⟩
    rw [eq,outerPhase,← ht]
    linarith only [k₁,k₂]
  · have k₂ := u.calibrated.forward (v := t) (u := A.c) (by linarith) (by linarith)
    unfold gap at k₂
    refine Or.inr ⟨t,⟨h,r⟩,ht,?_⟩
    rw [eq,outerPhase,← ht]
    linarith only [k₁,k₂]

/-- A marked excursion of positive length, either direction allowed. -/
def NegativeBetween (A : Reading) (k : Sectors A.γ) (x y : ℝ) : Prop :=
  ∀ t ∈ Ioo (min x y) (max x y), k.ρ (segPoint A t) < 0

theorem opposite_contacts (u : UnitPair A k b s d T) :
    ∃ p ∈ Ioo A.r A.c, ∃ q ∈ Ioo A.c (A.r+1), ∃ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (0:ℝ) 1,
      A.γ p = segPoint A x ∧ A.γ q = segPoint A y ∧ NegativeBetween A k x y := by
  obtain ⟨x,y,n,hx,hxy,hy,ex,ey,neg,jump⟩ := exists_excursion u
  have ix : x ∈ Ioo (0:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have iy : y ∈ Ioo (0:ℝ) 1 := ⟨hx.trans hxy,hy⟩
  have bn : NegativeBetween A k x y := by
    unfold NegativeBetween
    rwa [min_eq_left hxy.le,max_eq_right hxy.le]
  rcases contact_jump u ex with ⟨p,hp,ep,jp⟩|⟨p,hp,ep,jp⟩ <;>
    rcases contact_jump u ey with ⟨q,hq,eq,jq⟩|⟨q,hq,eq,jq⟩
  · exfalso
    apply outer_no_cross hxy ex ey neg (n+1)
    push_cast
    rcases jump with h|h
    · left; constructor <;> linarith [h.1,h.2]
    · right; constructor <;> linarith [h.1,h.2]
  · exact ⟨p,hp,q,hq,x,ix,y,iy,ep,eq,bn⟩
  · refine ⟨q,hq,p,hp,y,iy,x,ix,eq,ep,?_⟩
    unfold NegativeBetween
    rw [min_comm,max_comm]
    exact bn
  · exfalso
    apply outer_no_cross hxy ex ey neg n
    rwa [jp,jq] at jump

private theorem between_param {x y t : ℝ} (ne : x ≠ y) (ht : t ∈ Ioo (0:ℝ) 1) :
    x+t*(y-x) ∈ Ioo (min x y) (max x y) := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    constructor <;> linarith [mul_pos ht.1 (sub_pos.mpr h),
      mul_lt_of_lt_one_left (sub_pos.mpr h) ht.2]
  · rw [min_eq_right h.le,max_eq_left h.le]
    constructor <;> linarith [mul_pos ht.1 (sub_pos.mpr h),
      mul_lt_of_lt_one_left (sub_pos.mpr h) ht.2]

/-- Different phase levels would force a positive prediction on
the open negative chord, by the two-anchor crossing test. -/
theorem same_level (u : UnitPair A k b s d T)
    (ix : x ∈ Ioo (0:ℝ) 1) (iy : y ∈ Ioo (0:ℝ) 1) (hne : x ≠ y)
    (ep : A.γ p = segPoint A x) (eq : A.γ q = segPoint A y)
    (neg : NegativeBetween A k x y) : A.φ p = A.φ q := by
  have branches : branch k p q P = branch k p q (P * A.R) := by
    by_contra ne
    obtain ⟨v,hv,t,ht,he⟩ := exists_prediction_of_branch_ne u ne
    have E : SheetSeparation.predPoint A v = segPoint A (x+t*(y-x)) := by
      rw [he,ep,eq]
      unfold segPoint
      push_cast
      ring
    have hpos : 0 < k.ρ (SheetSeparation.predPoint A v) := (u.parents.2 _ hv).2.2
    rw [E] at hpos
    exact (not_le.mpr (neg _ (between_param hne ht))) hpos.le
  obtain ⟨m,hm⟩ := (half_integer_iff_inside A p).mpr ⟨x,ix,ep⟩
  obtain ⟨n,hn⟩ := (half_integer_iff_inside A q).mpr ⟨y,iy,eq⟩
  have e : chordPhase k p q P + 1/2 =
      chordPhase k p q (P * A.R) + 1/2 + ((m-n : ℤ) : ℝ) := by
    push_cast
    linarith only [chordPhase_sub u p q,hm,hn]
  unfold branch at branches
  rw [e,Int.floor_add_intCast] at branches
  rw [hm,hn,show m = n by omega]

/-- Both complementary loops are simple. Their windings about the
two predictions agree individually and the pair is exactly 1 and 0.
The chosen contacts are on opposite marked arcs, at one common
half-integer level, with the intervening segment strictly exterior. -/
theorem exists_exterior_pinch (u : UnitPair A k b s d T) :
    ∃ p ∈ Ioo A.r A.c, ∃ q ∈ Ioo A.c (A.r+1), ∃ x ∈ Ioo (0:ℝ) 1, ∃ y ∈ Ioo (0:ℝ) 1,
      A.γ p = segPoint A x ∧ A.γ q = segPoint A y ∧ x ≠ y ∧
      NegativeBetween A k x y ∧ A.φ p = A.φ q ∧
      PinchLoopLinking.pinchWindDiff A p q x y = 0 ∧
      PinchLoopLinking.pinchWindDiff A q (p+1) y x = 0 ∧
      ((commonWind A p q x y = 1 ∧ commonWind A q (p+1) y x = 0) ∨
       (commonWind A p q x y = 0 ∧ commonWind A q (p+1) y x = 1)) := by
  obtain ⟨p,hp,q,hq,x,hx,y,hy,ep,eq,neg⟩ := opposite_contacts u
  have hxy := contact_params_ne hp hq ep eq
  have he := same_level u hx hy hxy ep eq neg
  have hf : PinchLoopLinking.pinchWindDiff A p q x y = 0 := by
    rw [PinchLoopLinking.pinchWindDiff_eq hx hy,he,sub_self]
  refine ⟨p,hp,q,hq,x,hx,y,hy,ep,eq,hxy,neg,he,hf,?_,?_⟩
  · have h := PinchLoopLinking.pinchWindDiff_complementary u
      (x := p) (v := q) hx hy
    linarith
  · exact EmbeddedPinch.dichotomy u (hp.2.trans hq.1) (by linarith [hq.2,hp.1]) hx hy ep eq
      (fun t ht hmem => (neg t ht).ne ((k.boundary _).mpr hmem))

end SquarePeg.ExteriorBridge
end
