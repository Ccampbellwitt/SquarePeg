import SquarePeg.PairedDepthsEarlierAction

/-!
# Negative segments and earlier stationarity on one signed shift

Starting with inner marks r,x, write z for the outward movement of the
outer pair and v for the inward movement of the inner pair. The four
marks are r+z, x+z, r-v, x-v. On the two straight segments retained
here the gap is z+v. Both residuals are nonpositive and at least one
is strictly negative. The individual signs of the left and right changes
are not required.
-/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {r x H u v w a b s t : ℝ}

/-- Gap imposed by the inner equation after moving both inner marks inwards by v. -/
def earlierHeight (f g : ℝ → ℝ) (r x v : ℝ) := f (r-v) + g (x-v)

/-- Outer residual on that actual inner curve. -/
def earlierResidual (f g : ℝ → ℝ) (r x v : ℝ) :=
  let h := earlierHeight f g r x v
  f (r-v+h) + g (x-v+h) - h

/-- All witnesses retain the same signed shift x-r. The segment at v=0
has z ranging from a to b. The transverse segment at z=u ends at v.
The first stationary point occurs after an inward movement w. -/
structure EarlierSegments (f g F G : ℝ → ℝ) (r x H a b u v w : ℝ) : Prop where
  inner : f r + g x = H
  lower : a ∈ Ioo 0 u
  upper : b ∈ Ioo u H
  shift : |x-r| < u
  negative : outwardAction F G r x u < 0
  decreasing : outwardAction F G r x b < outwardAction F G r x u
  zeroA : f (r+a) + g (x+a) = a
  zeroB : f (r+b) + g (x+b) = b
  deficit : ∀ z ∈ Ioo a b, f (r+z) + g (x+z) < z
  move : v ∈ Ioo 0 (min r x)
  back : earlierHeight f g r x v = u+v
  inside : ∀ y ∈ Ico 0 v, u+y < earlierHeight f g r x y
  earlier : w ∈ Ioo 0 v
  stationary : earlierResidual f g r x w = 0
  before : ∀ y ∈ Ico 0 w, 0 < earlierResidual f g r x y

private theorem earlier_crossing (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) (rp : 0 < r) (xp : 0 < x) (less : |x-r| < u)
    (init : u < f r+g x) :
    ∃ v ∈ Ioo 0 (min r x), earlierHeight f g r x v = u+v ∧
      ∀ y ∈ Ico 0 v, u+y < earlierHeight f g r x y := by
  let Q := fun y => u+y-earlierHeight f g r x y
  have c : Continuous Q := by unfold Q earlierHeight; fun_prop
  have start : Q 0 < 0 := by simpa [Q,earlierHeight] using sub_neg.mpr init
  have stop : 0 < Q (min r x) := by
    unfold Q earlierHeight
    rcases le_total r x with rx|xr
    · rw [min_eq_left rx,sub_self,hf.1 _ le_rfl,zero_add]
      rcases rx.eq_or_lt with h|h
      · rw [show x-r = 0 by linarith,hg.1 _ le_rfl]
        linarith [abs_nonneg (x-r)]
      linarith [(hg.2 _ (sub_pos.mpr h)).2,le_abs_self (x-r)]
    rw [min_eq_right xr,sub_self,hg.1 _ le_rfl,add_zero]
    rcases xr.eq_or_lt with h|h
    · rw [show r-x = 0 by linarith,hf.1 _ le_rfl]
      linarith [abs_nonneg (x-r)]
    linarith [(hf.2 _ (sub_pos.mpr h)).2,neg_le_abs (x-r)]
  obtain ⟨v,hv,ev,prev⟩ := first_nonnegative_after c (lt_min rp xp) start stop.le
  have vm := lt_of_le_of_ne hv.2 (by rintro rfl; exact stop.ne' ev)
  exact ⟨v,⟨hv.1,vm⟩,(sub_eq_zero.mp ev).symm,fun y hy => sub_neg.mp (prev y hy)⟩

private theorem earlier_solve (cf : Continuous f) (cg : Continuous g)
    (init : f r + g x < f (r+(f r+g x)) + g (x+(f r+g x)))
    (vp : 0 < v) (low : f (r+u) + g (x+u) < u) (back : earlierHeight f g r x v = u+v) :
    ∃ w ∈ Ioo 0 v, earlierResidual f g r x w = 0 ∧
      ∀ y ∈ Ico 0 w, 0 < earlierResidual f g r x y := by
  let J := earlierResidual f g r x
  have c : Continuous (fun y => -J y) := by unfold J earlierResidual earlierHeight; fun_prop
  have start : 0 < J 0 := by simpa [J,earlierResidual,earlierHeight] using sub_pos.mpr init
  have stop : J v < 0 := by
    unfold J earlierResidual
    simp only [back,show r-v+(u+v) = r+u by ring,show x-v+(u+v) = x+u by ring]
    linarith
  obtain ⟨w,hw,ew,before⟩ := first_nonnegative_after c vp (neg_neg_of_pos start)
    (neg_nonneg.mpr stop.le)
  have eq : J w = 0 := neg_eq_zero.mp ew
  have wv := lt_of_le_of_ne hw.2 (by rintro rfl; exact stop.ne eq)
  exact ⟨w,⟨hw.1,wv⟩,eq,fun y hy => neg_neg_iff_pos.mp (before y hy)⟩

theorem earlier_segments_aux (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (rp : 0 < r) (xp : 0 < x) (hp : 0 < H) (inner : f r + g x = H)
    (gap : H < f (r+H) + g (x+H)) (top : outwardAction F G r x H = 0) :
    ∃ a b u v w, EarlierSegments f g F G r x H a b u v w := by
  obtain ⟨u,hu,shift,low,neg⟩ := earlier_deficit hf hg cf cg e j hp gap top
  let P := fun z => f (r+z) + g (x+z) - z
  have c : Continuous P := by unfold P; fun_prop
  have start : 0 < P 0 := by simpa [P,inner] using hp
  have stop : 0 < P H := sub_pos.mpr gap
  have pu : P u < 0 := sub_neg.mpr low
  obtain ⟨a,ha,ea,la⟩ := last_nonnegative_before c hu.1 start.le pu
  obtain ⟨b,hb,eb,lb⟩ := first_nonnegative_after c hu.2 pu stop.le
  have ap := lt_of_le_of_ne ha.1 (by rintro rfl; exact start.ne' ea)
  have bh := lt_of_le_of_ne hb.2 (by rintro rfl; exact stop.ne' eb)
  obtain ⟨v,hv,back,inside⟩ := earlier_crossing hf hg cf cg rp xp shift
    (show u < f r + g x by rw [inner]; exact hu.2)
  obtain ⟨w,hw,eq,before⟩ := earlier_solve cf cg (by rw [inner]; exact gap) hv.1 low back
  have d := outward_deriv e j r x
  have ca : Continuous (outwardAction F G r x) :=
    continuous_iff_continuousAt.mpr fun z => (d z).continuousAt
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope _ P hb.1 ca.continuousOn (fun y _ => d y)
  have down := lb z ⟨hz.1.le,hz.2⟩
  rw [ez,div_lt_iff₀ (sub_pos.mpr hb.1)] at down
  refine ⟨a,b,u,v,w,inner,⟨ap,ha.2⟩,⟨hb.1,bh⟩,shift,neg,by linarith only [down],
    sub_eq_zero.mp ea,sub_eq_zero.mp eb,?_,hv,back,inside,hw,eq,before⟩
  intro y hy
  apply sub_neg.mp
  rcases le_total y u with left|right
  · exact la y ⟨hy.1,left⟩
  exact lb y ⟨right,hy.2⟩

/-- A full-retreat zero and positive outer gap give two negative segments
and an earlier stationary point, for either sign of t-s. -/
theorem earlier_segments (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (h : NonnegativeInner f g (s,t,H)) (gap : H < f s + g t)
    (exact0 : jointMass F G s t H + ((t-s)^2-H^2)/2 = 0) :
    ∃ a b u v w, EarlierSegments f g F G (s-H) (t-H) H a b u v w := by
  have dep : H < min s t := h.depth
  obtain ⟨l,r⟩ := lt_min_iff.mp dep
  refine earlier_segments_aux hf hg cf cg e j (sub_pos.mpr l) (sub_pos.mpr r)
    h.pos h.inner (by simpa using gap) ?_
  simpa only [outwardAction,sub_add_cancel,show t-H-(s-H) = t-s by ring,jointMass] using exact0

end SquarePeg.ArcReturn.PairedDepths
