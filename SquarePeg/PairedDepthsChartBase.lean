import SquarePeg.PairedDepthsTerrain

/-! # Outer cuts with shift-dependent normal direction

At cutoff y the outer coordinates are t = y + u(z) and s = t - z.
The derivative of u gives the share of the first residual. The taper
at large shifts keeps both coordinates below y + 2T.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

def terrainShift (T : ℝ) (x : Vec) := 12*T*(x 2-1/2)
def terrainH (T : ℝ) (x : Vec) := 2*T*x 1

structure ShiftChart where
  u : ℝ → ℝ
  weight : ℝ → ℝ

namespace ShiftChart

structure Valid (P : ShiftChart) (T : ℝ) : Prop where
  pos : 0 < T
  zero : P.u 0 = 0
  deriv : ∀ z, HasDerivAt P.u (P.weight z) z
  cont : Continuous P.weight
  range : ∀ z, P.weight z ∈ Icc 0 1
  cap : ∀ z, P.u z ≤ 2*T ∧ P.u z - z ≤ 2*T

def right (P : ShiftChart) (T : ℝ) (x : Vec) := T*x 0 + P.u (terrainShift T x)
def left (P : ShiftChart) (T : ℝ) (x : Vec) := P.right T x - terrainShift T x
def point (P : ShiftChart) (T : ℝ) (x : Vec) : DepthTriple :=
  (P.left T x,P.right T x,terrainH T x)

def action (P : ShiftChart) (F G : ℝ → ℝ) (T : ℝ) (x : Vec) :=
  jointMass F G (P.left T x) (P.right T x) (terrainH T x) +
    (terrainShift T x ^ 2 - terrainH T x ^ 2)/2

def gradient (P : ShiftChart) (f g : ℝ → ℝ) (T : ℝ) (x : Vec) : Vec :=
  let s := P.left T x
  let t := P.right T x
  let h := terrainH T x
  fun i => if i = 0 then T * (leftChange f s t h + rightChange g s t h)
    else if i = 1 then 2*T*(f (s-h)+g (t-h)-h)
    else 12*T*tangentGap f g s t h (P.weight (terrainShift T x))

variable {f g F G : ℝ → ℝ} {T : ℝ} {P : ShiftChart} {x : Vec}

theorem Valid.u_cont (v : P.Valid T) : Continuous P.u :=
  continuous_iff_continuousAt.mpr fun z => (v.deriv z).continuousAt

theorem point_cont (v : P.Valid T) : Continuous (P.point T) := by
  have cu := v.u_cont
  unfold point left right terrainH terrainShift
  fun_prop

theorem diff (P : ShiftChart) (T : ℝ) (x : Vec) :
    P.right T x - P.left T x = terrainShift T x := by
  unfold left
  ring

theorem top (P : ShiftChart) (T : ℝ) (x : Vec) :
    P.right T x = T*x 0 + P.u (P.right T x - P.left T x) := by
  rw [diff]
  rfl

theorem monotone_pair {u w : ℝ → ℝ} (der : ∀ z, HasDerivAt u (w z) z)
    (rng : ∀ z, w z ∈ Icc 0 1) :
    Monotone u ∧ Monotone (fun z => z-u z) := by
  refine ⟨monotone_of_hasDerivAt_nonneg der (fun z => (rng z).1),?_⟩
  exact monotone_of_hasDerivAt_nonneg (f' := fun z => 1-w z)
    (fun z => (hasDerivAt_id' z).sub (der z)) (fun z => sub_nonneg.mpr (rng z).2)

theorem between (v : P.Valid T) (x : Vec) :
    min (P.left T x) (P.right T x) ≤ T*x 0 ∧ T*x 0 ≤ max (P.left T x) (P.right T x) := by
  obtain ⟨m,n⟩ := monotone_pair v.deriv v.range
  unfold left right
  rcases le_total (terrainShift T x) 0 with q|q
  · exact ⟨(min_le_right _ _).trans (by linarith only [m q,v.zero]),
      le_max_of_le_left (by have k := n q; dsimp only at k; linarith only [k,v.zero])⟩
  exact ⟨(min_le_left _ _).trans (by have k := n q; dsimp only at k; linarith only [k,v.zero]),
    le_max_of_le_right (by linarith only [m q,v.zero])⟩

theorem bounds (v : P.Valid T) (hx : x ∈ domain) :
    max (P.left T x) (P.right T x) ≤ 3*T ∧ 0 ≤ terrainH T x ∧ terrainH T x ≤ 2*T := by
  have tp := v.pos
  unfold terrainH left right
  refine ⟨max_le ?_ ?_,mul_nonneg (by positivity) (hx 1).1,
    mul_le_of_le_one_right (by positivity) (hx 1).2⟩
  all_goals
    obtain ⟨a,b⟩ := v.cap (terrainShift T x)
    linarith only [a,b,mul_le_of_le_one_right tp.le (hx 0).2]

theorem inner (tp : 0 < T) (tz : Tangent (P.gradient f g T) x) :
    f (P.left T x-terrainH T x)+g (P.right T x-terrainH T x) = terrainH T x ∧
    tangentGap f g (P.left T x) (P.right T x) (terrainH T x)
      (P.weight (terrainShift T x)) = 0 := by
  obtain ⟨a,b⟩ := tz
  simp [gradient,tp.ne'] at a b
  exact ⟨sub_eq_zero.mp a,b⟩

theorem outer (tp : 0 < T) (tz : Tangent (P.gradient f g T) x)
    (pos : 0 < P.gradient f g T x 0) :
    terrainH T x < f (P.left T x) + g (P.right T x) := by
  simp only [gradient,if_true] at pos
  have v := pos_of_mul_pos_right pos tp.le
  have j := (inner tp tz).1
  unfold leftChange rightChange at v
  linarith only [j,v]

theorem inner_shift (hf : InCone f) (hg : InCone g) {s t h : ℝ}
    (k : NonnegativeInner f g (s,t,h)) : |t-s| < min s t := by
  obtain ⟨hp,dep,_,l,r⟩ := k
  change h < min s t at dep
  change 0 ≤ leftChange f s t h at l
  change 0 ≤ rightChange g s t h at r
  unfold leftChange at l
  unfold rightChange at r
  rcases le_total s t with a|a
  · rw [min_eq_left a,abs_of_nonneg (sub_nonneg.mpr a)]
    have sp := hp.trans (lt_min_iff.mp dep).1
    linarith only [l,(hf.2 _ sp).2,nonnegative_height hf (s-h)]
  rw [min_eq_right a,abs_of_nonpos (sub_nonpos.mpr a)]
  have tp := hp.trans (lt_min_iff.mp dep).2
  linarith only [r,(hg.2 _ tp).2,nonnegative_height hg (t-h)]

theorem tangent (hf : InCone f) (hg : InCone g) (v : P.Valid T)
    (hx : x ∈ domain) (tz : Tangent (P.gradient f g T) x)
    (pos : 0 < P.gradient f g T x 0) :
    0 < x 0 ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 ∧
    NonnegativeInner f g (P.point T x) ∧ T*x 0 ≤ cutoff (P.point T x) ∧
    cutoff (P.point T x) ≤ 2*(T*x 0) := by
  have tp := v.pos
  obtain ⟨inner,crit⟩ := inner tp tz
  have outer := outer tp tz pos
  obtain ⟨size,hn,_⟩ := bounds v hx
  obtain ⟨an,ah⟩ := v.range (terrainShift T x)
  have hp := hn.lt_of_ne (by
    intro e
    rw [← e,sub_zero,sub_zero] at inner
    linarith only [outer,e,inner])
  obtain ⟨dep,l,r⟩ := outer_cut_geometry hf hg hp an ah inner outer crit
  have sm := between v x
  have sp := hp.trans_le (dep.le.trans (min_le_left _ _))
  have tpos := hp.trans_le (dep.le.trans (min_le_right _ _))
  have bound : terrainH T x < T*x 0 := dep.trans_le sm.1
  have y := hp.trans bound
  refine ⟨pos_of_mul_pos_right y tp.le,?_,?_,⟨hp,dep,inner,l,r⟩,sm.2,?_⟩
  · unfold terrainH at hp bound
    exact ⟨pos_of_mul_pos_right hp (by positivity),
      (mul_lt_mul_left (show 0 < 2*T by positivity)).mp
        (by linarith only [tp,bound,mul_le_of_le_one_right tp.le (hx 0).2])⟩
  · have d := diff P T x
    unfold terrainShift at d
    have u := (max_le_iff.mp size).1
    have upper := (max_le_iff.mp size).2
    constructor
    · apply (mul_lt_mul_left tp).mp
      linarith only [d,u,tpos,tp]
    apply (mul_lt_mul_left tp).mp
    linarith only [d,upper,sp,tp]
  change max (P.left T x) (P.right T x) ≤ _
  have d := (inner_shift hf hg (s := P.left T x) (t := P.right T x)
    (h := terrainH T x) ⟨hp,dep,inner,l,r⟩).trans_le sm.1
  obtain ⟨lo,hi⟩ := abs_lt.mp d
  rcases min_le_iff.mp sm.1 with a|a <;>
    exact max_le (by linarith only [lo,hi,a,y]) (by linarith only [lo,hi,a,y])

theorem shift_lt (hf : InCone f) (hg : InCone g) (v : P.Valid T)
    (hx : x ∈ domain) (tz : Tangent (P.gradient f g T) x)
    (pos : 0 < P.gradient f g T x 0) : |terrainShift T x| < T := by
  have k := (tangent hf hg v hx tz pos).2.2.2.1
  unfold point at k
  rw [← diff P T x]
  exact (inner_shift hf hg k).trans_le ((between v x).1.trans
    (mul_le_of_le_one_right v.pos.le (hx 0).2))

end ShiftChart
end SquarePeg.ArcReturn.PairedDepths
end
