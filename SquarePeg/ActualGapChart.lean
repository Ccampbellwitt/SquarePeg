import SquarePeg.MatchedChart
import SquarePeg.MovingMarkedCut

/-! Actual denominator-free matched-ends gap chart. The whole offset
interval is available on every compact positive gap band. Compactness
controls the physical side on closed bands and at both collapsing gap
ends. Only actual clopen label isolation and observer cuts are supplied
as hypotheses. -/

noncomputable section
namespace SquarePeg.ActualGapChart
open Set Filter Metric Grid Real DiagonalMeans AngularIndex
  MatchedChart LocalDegree
open scoped unitInterval Topology Classical

theorem ordered_cont {γ : ℝ → ℂ} (c : Continuous γ) (positive : Bool) :
    Continuous (orderedCurve γ positive) := by
  cases positive
  · exact c.comp continuous_neg
  · exact c

theorem ordered_periodic {γ : ℝ → ℂ} (hp : Function.Periodic γ 1)
    (positive : Bool) : Function.Periodic (orderedCurve γ positive) 1 := by
  cases positive
  · intro x
    change γ (-(x+1))=γ (-x)
    have e := hp ((-x)-1)
    rw [show (-x)-1+1=-x by ring] at e
    rw [show -(x+1)=(-x)-1 by ring]
    exact e.symm
  · exact hp

/-- The actual true mark whose parameter owns the horizontal cut. -/
inductive Anchor where
  | A | B | C

def anchorShift (T : Anchor) (r a : ℝ) : ℝ :=
  match T with
  | .A => a
  | .B => 0
  | .C => a-r

def fullMiddle (l u : ℝ) (x : Box) : ℝ := l+(u-l)*(x.1:ℝ)
def fullOffset (p : Cube) : ℝ := (p.1:ℝ)*(p.2.2:ℝ)

/-- Side extends continuously across the two gap ends. -/
def fullSide (γ : ℝ → ℂ) (positive : Bool) (T : Anchor) (l u : ℝ) (p : Cube) : ℝ :=
  ‖orderedCurve γ positive (fullMiddle l u p.2+anchorShift T (p.1:ℝ) (fullOffset p)+(p.1:ℝ)-fullOffset p) -
    orderedCurve γ positive (fullMiddle l u p.2+anchorShift T (p.1:ℝ) (fullOffset p)-fullOffset p)‖

theorem fullSide_cont {γ : ℝ → ℂ} (c : Continuous γ) (positive : Bool) (T : Anchor) (l u : ℝ) :
    Continuous (fullSide γ positive T l u) := by
  have co := ordered_cont c positive
  cases T <;> unfold fullSide fullMiddle fullOffset anchorShift <;> fun_prop

theorem fullSide_zero (γ : ℝ → ℂ) (positive : Bool) (T : Anchor) (l u : ℝ) (x : Box) :
    fullSide γ positive T l u (0,x)=0 := by
  simp [fullSide,fullOffset]

theorem fullSide_one {γ : ℝ → ℂ} (hp : Function.Periodic γ 1)
    (positive : Bool) (T : Anchor) (l u : ℝ) (x : Box) :
    fullSide γ positive T l u (1,x)=0 := by
  have z (t a : ℝ) :
      ‖orderedCurve γ positive (t+1-a)-orderedCurve γ positive (t-a)‖=0 := by
    rw [show t+1-a=(t-a)+1 by ring,ordered_periodic hp positive (t-a),sub_self,norm_zero]
  exact z (fullMiddle l u x+anchorShift T 1 (fullOffset (1,x))) (fullOffset (1,x))

/-- A uniform small upper bound near an entire endpoint row. The
proof uses compactness, not a modulus of differentiability. -/
theorem uniform_end_small {f : Cube → ℝ} (cf : Continuous f) (e : I)
    (ends : ∀ x : Box, f (e,x)=0) {ell : ℝ} (hl : 0<ell) :
    ∃ δ>0, ∀ (t : I) (x : Box), dist t e<δ → f (t,x)<ell := by
  let K : Set Cube := {p | p.1=e}
  have ck : IsCompact K := (isClosed_eq continuous_fst continuous_const).isCompact
  let cover : Set (Set Cube) := {U | IsOpen U ∧ ∀ p∈U, f p<ell}
  have full : K ⊆ ⋃₀ cover := by
    intro p hp
    refine mem_sUnion.mpr ⟨{p | f p<ell},⟨isOpen_lt cf continuous_const,fun _ h => h⟩,?_⟩
    change p.1=e at hp
    have q : p=(e,p.2) := Prod.ext hp rfl
    change f p<ell
    rw [q,ends]
    exact hl
  obtain ⟨δ,hδ,small⟩ := lebesgue_number_lemma_of_metric_sUnion ck
    (fun _ hU => hU.1) full
  refine ⟨δ,hδ,?_⟩
  intro t x ht
  obtain ⟨U,hU,near⟩ := small (e,x) (show (e,x)∈K from rfl)
  apply hU.2 (t,x)
  apply near
  exact max_lt ht (by simpa using hδ)

theorem fullSide_small_zero {γ : ℝ → ℂ} (c : Continuous γ) (positive : Bool)
    (T : Anchor) (l u : ℝ) {ell : ℝ} (hl : 0<ell) :
    ∃ δ>0, ∀ (t : I) (x : Box), dist t 0<δ → fullSide γ positive T l u (t,x)<ell :=
  uniform_end_small (fullSide_cont c positive T l u) 0
    (fullSide_zero γ positive T l u) hl

theorem fullSide_small_one {γ : ℝ → ℂ} (c : Continuous γ)
    (hp : Function.Periodic γ 1) (positive : Bool) (T : Anchor) (l u : ℝ) {ell : ℝ} (hl : 0<ell) :
    ∃ δ>0, ∀ (t : I) (x : Box), dist t 1<δ → fullSide γ positive T l u (t,x)<ell :=
  uniform_end_small (fullSide_cont c positive T l u) 1
    (fullSide_one hp positive T l u) hl

theorem fullSide_pos {γ : ℝ → ℂ}
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (T : Anchor) (l u : ℝ) (r : I) (hr0 : 0<(r:ℝ)) (hr1 : (r:ℝ)<1) (x : Box) :
    0<fullSide γ positive T l u (r,x) := by
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  exact Ne.symm (orderedCurve_inj hi positive
    (fullMiddle l u x+anchorShift T r (fullOffset (r,x))-fullOffset (r,x))
    (fullMiddle l u x+anchorShift T r (fullOffset (r,x))+(r:ℝ)-fullOffset (r,x)) (by linarith) (by linarith))

/-- A positive floor at every strictly positive fixed gap row. -/
theorem fullSide_floor {γ : ℝ → ℂ} (c : Continuous γ)
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (T : Anchor) (l u : ℝ) (r : I) (hr0 : 0<(r:ℝ)) (hr1 : (r:ℝ)<1) :
    ∃ m>0, ∀ x : Box, m≤fullSide γ positive T l u (r,x) := by
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((fullSide_cont c positive T l u).comp (continuous_const.prodMk continuous_id)).continuousOn
  exact ⟨_,fullSide_pos hi positive T l u r hr0 hr1 x,fun y => h (mem_univ y)⟩

/-- Explicit choice of BOTH collar ends. The same observer-parameter
interval is used throughout. At the two interior rims every size is
strictly above ell; near either collapsing gap end every size is
below ell. No transversality or monotone physical size is assumed. -/
theorem two_collar_bounds {γ : ℝ → ℂ} (c : Continuous γ)
    (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (T : Anchor) (l u : ℝ) (r0 r1 : I)
    (h0 : 0<(r0:ℝ)) (h01 : (r0:ℝ)<(r1:ℝ)) (h1 : (r1:ℝ)<1) :
    ∃ m>0, ∀ ell, 0<ell → ell<m →
      ∃ a b : I, 0<(a:ℝ) ∧ (a:ℝ)<(r0:ℝ) ∧
        (r1:ℝ)<(b:ℝ) ∧ (b:ℝ)<1 ∧
        ∀ x : Box, fullSide γ positive T l u (a,x)<ell ∧
          ell<fullSide γ positive T l u (r0,x) ∧
          ell<fullSide γ positive T l u (r1,x) ∧
          fullSide γ positive T l u (b,x)<ell := by
  obtain ⟨m0,hm0,floor0⟩ := fullSide_floor c hi positive T l u r0 h0 (h01.trans h1)
  obtain ⟨m1,hm1,floor1⟩ := fullSide_floor c hi positive T l u r1 (h0.trans h01) h1
  refine ⟨min m0 m1,lt_min hm0 hm1,?_⟩
  intro ell he hm
  obtain ⟨d0,hd0,small0⟩ := fullSide_small_zero c positive T l u he
  obtain ⟨d1,hd1,small1⟩ := fullSide_small_one c hp positive T l u he
  let w0 := min d0 (r0:ℝ)/2
  let w1 := min d1 (1-(r1:ℝ))/2
  have w0p : 0<w0 := div_pos (lt_min hd0 h0) (by norm_num)
  have w1p : 0<w1 := div_pos (lt_min hd1 (sub_pos.mpr h1)) (by norm_num)
  have w0r : w0<(r0:ℝ) := by
    unfold w0
    linarith [min_le_right d0 (r0:ℝ)]
  have w1r : w1<1-(r1:ℝ) := by
    unfold w1
    linarith [min_le_right d1 (1-(r1:ℝ))]
  have w0d : w0<d0 := by
    unfold w0
    linarith [min_le_left d0 (r0:ℝ)]
  have w1d : w1<d1 := by
    unfold w1
    linarith [min_le_left d1 (1-(r1:ℝ))]
  let a : I := ⟨w0,⟨w0p.le,(w0r.trans (h01.trans h1)).le⟩⟩
  let b : I := ⟨1-w1,⟨by linarith [h0.trans h01],by linarith⟩⟩
  have da : dist a 0<d0 := by
    change dist w0 (0:ℝ)<d0
    rw [Real.dist_eq,sub_zero,abs_of_pos w0p]
    exact w0d
  have db : dist b 1<d1 := by
    change dist (1-w1) (1:ℝ)<d1
    rw [Real.dist_eq,show (1-w1)-1=-w1 by ring,abs_neg,abs_of_pos w1p]
    exact w1d
  refine ⟨a,b,w0p,w0r,?_,?_,fun x => ?_⟩
  · change (r1:ℝ)<1-w1
    linarith
  · change 1-w1<1
    linarith
  · exact ⟨small0 a x da,(hm.trans_le (min_le_left _ _)).trans_le (floor0 x),
      (hm.trans_le (min_le_right _ _)).trans_le (floor1 x),small1 b x db⟩

structure Window where
  anchor : Anchor
  left : ℝ
  right : ℝ
  lo : ℝ
  hi : ℝ
  left_lt_right : left<right
  lo_pos : 0<lo
  ordered : lo<hi
  hi_lt_one : hi<1

namespace Window
variable (W : Window)

def gap (p : Cube) : ℝ := W.lo + (W.hi-W.lo)*(p.1:ℝ)
def offset (p : Cube) : ℝ := W.gap p*(p.2.2:ℝ)
def middle (p : Cube) : ℝ := fullMiddle W.left W.right p.2+anchorShift W.anchor (W.gap p) (W.offset p)

theorem gap_bounds (p : Cube) : W.gap p ∈ Icc W.lo W.hi := by
  have d : 0≤W.hi-W.lo := sub_nonneg.mpr W.ordered.le
  constructor
  · unfold gap
    linarith [mul_nonneg d p.1.property.1]
  · unfold gap
    linarith [mul_le_mul_of_nonneg_left p.1.property.2 d]

theorem gap_pos (p : Cube) : 0<W.gap p := W.lo_pos.trans_le (W.gap_bounds p).1
theorem gap_lt_one (p : Cube) : W.gap p<1 := (W.gap_bounds p).2.trans_lt W.hi_lt_one

def gapUnit (p : Cube) : I := ⟨W.gap p,⟨(W.gap_pos p).le,(W.gap_lt_one p).le⟩⟩

theorem gap_cont : Continuous W.gap := by unfold gap; fun_prop
theorem offset_cont : Continuous W.offset :=
  W.gap_cont.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
theorem middle_cont : Continuous W.middle := by
  have base : Continuous (fun p : Cube => fullMiddle W.left W.right p.2) := by
    unfold fullMiddle
    fun_prop
  have shift : Continuous (fun p : Cube => anchorShift W.anchor (W.gap p) (W.offset p)) := by
    cases h : W.anchor
    · simpa only [h,anchorShift] using W.offset_cont
    · simpa only [h,anchorShift] using (continuous_const : Continuous (fun _ : Cube => (0:ℝ)))
    · simpa only [h,anchorShift] using W.offset_cont.sub W.gap_cont
  exact base.add shift

def X (γ : ℝ → ℂ) (positive : Bool) (p : Cube) :=
  orderedCurve γ positive (W.middle p+W.gap p-W.offset p)
def Y (γ : ℝ → ℂ) (positive : Bool) (p : Cube) :=
  orderedCurve γ positive (W.middle p-W.offset p)
def Z (γ : ℝ → ℂ) (positive : Bool) (p : Cube) :=
  orderedCurve γ positive (W.middle p)

/-- The selected observer has precisely the horizontal coordinate. -/
theorem anchor_actual (γ : ℝ → ℂ) (positive : Bool) (p : Cube) :
    (match W.anchor with
      | .A => W.Y γ positive p
      | .B => W.Z γ positive p
      | .C => W.X γ positive p) =
      orderedCurve γ positive (fullMiddle W.left W.right p.2) := by
  cases h : W.anchor <;> simp [X,Y,Z,middle,anchorShift,h] <;> congr 1 <;> ring

theorem X_cont {γ : ℝ → ℂ} (c : Continuous γ) (positive : Bool) :
    Continuous (W.X γ positive) :=
  (ordered_cont c positive).comp ((W.middle_cont.add W.gap_cont).sub W.offset_cont)

theorem Y_cont {γ : ℝ → ℂ} (c : Continuous γ) (positive : Bool) :
    Continuous (W.Y γ positive) :=
  (ordered_cont c positive).comp (W.middle_cont.sub W.offset_cont)

theorem Z_cont {γ : ℝ → ℂ} (c : Continuous γ) (positive : Bool) :
    Continuous (W.Z γ positive) := (ordered_cont c positive).comp W.middle_cont

def residual (γ : ℝ → ℂ) (positive : Bool) (p : Cube) : ℂ :=
  W.Y γ positive p-W.Z γ positive p-target*(W.X γ positive p-W.Z γ positive p)

theorem residual_cont {γ : ℝ → ℂ} (c : Continuous γ) (positive : Bool) :
    Continuous (W.residual γ positive) :=
  ((W.Y_cont c positive).sub (W.Z_cont c positive)).sub
    (continuous_const.mul ((W.X_cont c positive).sub (W.Z_cont c positive)))

def side (γ : ℝ → ℂ) (positive : Bool) (p : Cube) : ℝ :=
  ‖W.X γ positive p-W.Y γ positive p‖

theorem side_cont {γ : ℝ → ℂ} (c : Continuous γ) (positive : Bool) :
    Continuous (W.side γ positive) := ((W.X_cont c positive).sub (W.Y_cont c positive)).norm

theorem side_eq_full (γ : ℝ → ℂ) (positive : Bool) (p : Cube) :
    W.side γ positive p=fullSide γ positive W.anchor W.left W.right (W.gapUnit p,p.2) := rfl

theorem side_pos {γ : ℝ → ℂ}
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (p : Cube) : 0<W.side γ positive p := by
  rw [side_eq_full]
  exact fullSide_pos hi positive W.anchor W.left W.right (W.gapUnit p)
    (W.gap_pos p) (W.gap_lt_one p) p.2

theorem side_floor {γ : ℝ → ℂ} (c : Continuous γ)
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) : ∃ m>0, ∀ p : Cube, m≤W.side γ positive p := by
  obtain ⟨p,_,h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (W.side_cont c positive).continuousOn
  exact ⟨_,W.side_pos hi positive p,fun q => h (mem_univ q)⟩

def loUnit : I := ⟨W.lo,⟨W.lo_pos.le,(W.ordered.trans W.hi_lt_one).le⟩⟩
def hiUnit : I := ⟨W.hi,⟨(W.lo_pos.trans W.ordered).le,W.hi_lt_one.le⟩⟩

@[simp] theorem gapUnit_low (x : Box) : W.gapUnit (0,x)=W.loUnit := by
  apply Subtype.ext
  change W.lo+(W.hi-W.lo)*((0:I):ℝ)=W.lo
  simp

@[simp] theorem gapUnit_high (x : Box) : W.gapUnit (1,x)=W.hiUnit := by
  apply Subtype.ext
  change W.lo+(W.hi-W.lo)*((1:I):ℝ)=W.hi
  simp <;> ring

theorem side_row_low (γ : ℝ → ℂ) (positive : Bool) (x : Box) :
    W.side γ positive (0,x)=fullSide γ positive W.anchor W.left W.right (W.loUnit,x) := by
  rw [side_eq_full,gapUnit_low]

theorem side_row_high (γ : ℝ → ℂ) (positive : Bool) (x : Box) :
    W.side γ positive (1,x)=fullSide γ positive W.anchor W.left W.right (W.hiUnit,x) := by
  rw [side_eq_full,gapUnit_high]

/-- The two collision faces cannot contain any base roots. -/
theorem not_zero_collision {γ : ℝ → ℂ}
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (p : Cube) (face : p.2.2=0 ∨ p.2.2=1) :
    W.residual γ positive p≠0 := by
  intro eq
  rcases face with h|h
  · have ha : W.offset p=0 := by simp [offset,h]
    have rY : W.Y γ positive p=W.Z γ positive p := by simp [Y,Z,ha]
    have rX : W.X γ positive p≠W.Z γ positive p := by
      rw [X,Z,ha,sub_zero]
      exact Ne.symm (orderedCurve_inj hi positive (W.middle p) (W.middle p+W.gap p)
        (by linarith [W.gap_pos p]) (by linarith [W.gap_lt_one p]))
    have nt : target≠0 := by
      apply div_ne_zero _ (by norm_num)
      intro e
      have re := congrArg Complex.re e
      norm_num at re
    unfold residual at eq
    rw [rY,sub_self,zero_sub,neg_eq_zero] at eq
    exact (mul_ne_zero nt (sub_ne_zero.mpr rX)) eq
  · have ha : W.offset p=W.gap p := by simp [offset,h]
    have rX : W.X γ positive p=W.Z γ positive p := by simp [X,Z,ha]
    have rY : W.Y γ positive p≠W.Z γ positive p := by
      rw [Y,Z,ha]
      exact orderedCurve_inj hi positive (W.middle p-W.gap p) (W.middle p)
        (by linarith [W.gap_pos p]) (by linarith [W.gap_lt_one p])
    unfold residual at eq
    rw [rX,sub_self,mul_zero,sub_zero] at eq
    exact rY (sub_eq_zero.mp eq)

theorem genuine {γ : ℝ → ℂ}
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (z : MovingZero (W.residual γ positive)) :
    W.X γ positive z.val≠W.Z γ positive z.val ∧
    W.X γ positive z.val≠W.Y γ positive z.val ∧
    W.Y γ positive z.val≠W.Z γ positive z.val := by
  have h0 : z.val.2.2≠0 := fun e => W.not_zero_collision hi positive z.val (.inl e) z.property
  have h1 : z.val.2.2≠1 := fun e => W.not_zero_collision hi positive z.val (.inr e) z.property
  have a : 0<(z.val.2.2:ℝ) := by
    refine lt_of_le_of_ne z.val.2.2.property.1 ?_
    intro e
    exact h0 (Subtype.ext e.symm)
  have b : (z.val.2.2:ℝ)<1 := by
    refine lt_of_le_of_ne z.val.2.2.property.2 ?_
    intro e
    exact h1 (Subtype.ext e)
  exact chart_distinct hi positive (W.middle z.val) (W.gap z.val) (W.offset z.val)
    ⟨W.gap_pos z.val,W.gap_lt_one z.val⟩
    ⟨mul_pos (W.gap_pos z.val) a,
      mul_lt_of_lt_one_right (W.gap_pos z.val) b⟩

/-- At a genuine root the normalized equation is precisely the same
equation, without any new roots from a collapsed denominator. -/
theorem ratio_root {γ : ℝ → ℂ} (positive : Bool)
    (p : Cube) (nz : W.X γ positive p≠W.Z γ positive p) :
    W.residual γ positive p=0 ↔
      ratio (W.X γ positive p) (W.Y γ positive p) (W.Z γ positive p)=target := by
  unfold residual ratio
  rw [sub_eq_zero,div_eq_iff (sub_ne_zero.mpr nz)]

/-- The undivided chart residual is a fixed nonzero complex
multiple of the original right-triangle residual, even off its
zero locus and on the normalized offset faces. -/
theorem residual_eq_geometry (γ : ℝ → ℂ) (positive : Bool) (p : Cube) :
    W.residual γ positive p = -target*(W.X γ positive p-W.Y γ positive p -
      Complex.I*(W.Z γ positive p-W.Y γ positive p)) := by
  unfold residual target
  linear_combination ((W.Y γ positive p-W.Z γ positive p)/2)*Complex.I_mul_I

private theorem target_nonzero : target≠0 := by
  apply div_ne_zero _ (by norm_num)
  intro e
  have re := congrArg Complex.re e
  norm_num at re

theorem geometry_root (γ : ℝ → ℂ) (positive : Bool) (p : Cube) :
    W.residual γ positive p=0 ↔
      W.X γ positive p-W.Y γ positive p =
        Complex.I*(W.Z γ positive p-W.Y γ positive p) := by
  rw [residual_eq_geometry,mul_eq_zero,or_iff_right (neg_ne_zero.mpr target_nonzero),sub_eq_zero]

/-- The other leg used in the all-gap geometric residual has the same
physical size at every actual base root. No choice of leg changes
the scalar cut on that root space. -/
theorem other_leg_size (γ : ℝ → ℂ) (positive : Bool)
    (z : MovingZero (W.residual γ positive)) :
    W.side γ positive z.val=‖W.Z γ positive z.val-W.Y γ positive z.val‖ := by
  unfold side
  rw [(W.geometry_root γ positive z.val).mp z.property,norm_mul,Complex.norm_I,one_mul]

/-- The original selected root set needs clearance at the protected
observer parameter cuts only, since the two offset walls are already clear. -/
def actualSelection {γ : ℝ → ℂ}
    (hi : ∀ u v : ℝ, u<v → v<u+1 → γ u≠γ v)
    (positive : Bool) (h : Cube × I → ℝ)
    (U : Set (Zeros (MovingMarkedCut.restrictMarker (W.residual γ positive) h)))
    (cl : IsClopen U)
    (ends : ∀ z ∈ U, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1)
    (observer_clear : ∀ z ∈ U, z.val.1.val.2.1≠0 ∧ z.val.1.val.2.1≠1) :
    MovingMarkedCut.MarkedSelection (W.residual γ positive) h where
  roots := U
  clopen := cl
  ends := ends
  inside z hz :=
    ⟨(observer_clear z hz).1,(observer_clear z hz).2,
      fun e => W.not_zero_collision hi positive z.val.1.val (.inl e) z.val.1.property,
      fun e => W.not_zero_collision hi positive z.val.1.val (.inr e) z.val.1.property⟩

/-- The upper-gap collar uses the negative of the original size row
so both cut theorems have lower-negative / upper-positive signs.
The sign of the ordinary geometric degree under reversing this row
is an additional paper comparison, not an asserted mesh identity. -/
def sizeCut (γ : ℝ → ℂ) (positive increasing : Bool) (ell : ℝ) (p : Cube) : ℝ :=
  if increasing then W.side γ positive p-ell else ell-W.side γ positive p

theorem sizeCut_cont {γ : ℝ → ℂ} (c : Continuous γ) (positive increasing : Bool) (ell : ℝ) :
    Continuous (W.sizeCut γ positive increasing ell) := by
  cases increasing
  · exact continuous_const.sub (W.side_cont c positive)
  · exact (W.side_cont c positive).sub continuous_const

theorem physical_cut_index {γ : ℝ → ℂ} (cg : Continuous γ) (positive increasing : Bool)
    {h : Cube × I → ℝ} (ch : Continuous h)
    (S : MovingMarkedCut.MarkedSelection (W.residual γ positive) h)
    (ell : ℝ) (low : ∀ x : Box, W.sizeCut γ positive increasing ell (0,x)<0)
    (high : ∀ x : Box, 0<W.sizeCut γ positive increasing ell (1,x)) :
    ∃ (s : Finset ℤ) (a : ℤ → Cube → ℝ),
      0∉s ∧
      (∀ z, S.fiberMass ch z≠0 → S.fiberMass ch z∈s) ∧
      (∀ k, Continuous (a k)) ∧
      (∀ k (z : MovingZero (W.residual γ positive)),
        a k z.val = if S.fiberMass ch z=k then -1 else 1) ∧
      ∀ᶠ n : ℕ in atTop, ObliqueCut.integerScalarCutFlux
        (W.residual γ positive) (W.sizeCut γ positive increasing ell) s a n =
        2*π*(((S.slice 0).multiplicity (MovingMarkedCut.sliceMarker_cont ch 0)).index
          (continuous_movingSlice (W.residual_cont cg positive) 0):ℝ) := by
  apply S.marked_cut_index (W.residual_cont cg positive) ch (W.sizeCut_cont cg positive increasing ell)
  · rintro ⟨⟨t,x⟩,e⟩ _ eq
    change t=0 at eq
    subst t
    exact low x
  · rintro ⟨⟨t,x⟩,e⟩ _ eq
    change t=1 at eq
    subst t
    exact high x

end Window
end SquarePeg.ActualGapChart
end
