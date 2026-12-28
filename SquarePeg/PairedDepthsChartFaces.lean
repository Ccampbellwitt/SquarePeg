import SquarePeg.PairedDepthsChartDeriv
import SquarePeg.PairedDepthsEdgeSlope

/-! # Boundary signs and critical points on general outer cuts -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftChart
open Lattice Set

variable {f g F G : ℝ → ℝ} {T L : ℝ} {P : ShiftChart} {x : Vec}

/-- The end faces have shift of magnitude 6T and retreat at most 2T. -/
theorem uniform_ends (hf : InCone f) (hg : InCone g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (v : P.Valid T) (hx : x ∈ domain)
    (edge : x 2 = 0 ∨ x 2 = 1) : 16*T^2 ≤ P.action F G T x := by
  obtain ⟨_,hn,hh⟩ := bounds v hx
  have mf := monotone_of_hasDerivAt_nonneg (f' := f) e (nonnegative_height hf)
  have mg := monotone_of_hasDerivAt_nonneg (f' := g) j (nonnegative_height hg)
  unfold action jointMass
  apply le_add_of_nonneg_of_le
  · exact add_nonneg (sub_nonneg.mpr (mf (sub_le_self _ hn)))
      (sub_nonneg.mpr (mg (sub_le_self _ hn)))
  have sq := pow_le_pow_left₀ hn hh 2
  unfold terrainShift
  rcases edge with u|u <;> rw [u] <;> linarith only [sq]

private theorem side (hf : InCone f) (hg : InCone g)
    (v : P.Valid T) (hx : x ∈ domain) :
    (x 2 = 0 → P.gradient f g T x 2 < 0) ∧
    (x 2 = 1 → 0 < P.gradient f g T x 2) := by
  have tp := v.pos
  obtain ⟨size,hn,_⟩ := bounds v hx
  obtain ⟨an,ah⟩ := v.range (terrainShift T x)
  have mx := (mul_nonneg tp.le (hx 0).1).trans (between v x).2
  have d := diff P T x
  unfold terrainShift at d
  simp only [gradient,show (2 : Axis) ≠ 0 by decide,show (2 : Axis) ≠ 1 by decide,if_false]
  constructor
  · intro z
    rw [z] at d
    have ts : P.right T x < P.left T x := by linarith only [d,tp]
    rw [max_eq_left ts.le] at size mx
    exact mul_neg_of_pos_of_neg (by positivity)
      (bottom_left hf hg mx (by linarith only [size,d,tp]) ts hn an ah)
  intro z
  rw [z] at d
  have st : P.left T x < P.right T x := by linarith only [d,tp]
  rw [max_eq_right st.le] at size mx
  exact mul_pos (by positivity)
    (bottom_right hf hg mx (by linarith only [size,d,tp]) st hn an ah)

private theorem zero_height (P : ShiftChart) (T : ℝ) (x : Vec)
    (z : terrainH T x = 0)
    (crit : tangentGap f g (P.left T x) (P.right T x) (terrainH T x)
      (P.weight (terrainShift T x)) = 0) :
    P.left T x = P.right T x ∧ P.action F G T x = 0 := by
  unfold tangentGap leftChange rightChange at crit
  rw [z,sub_zero,sub_zero] at crit
  have eq : P.left T x = P.right T x := by linarith only [crit]
  refine ⟨eq,?_⟩
  have d := diff P T x
  rw [eq,sub_self] at d
  simp [action,jointMass,z,← d]

theorem critical (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (v : P.Valid T)
    (tl : 6*T ≤ L) (hx : x ∈ domain) (zero : ∀ i, P.gradient f g T x i = 0) :
    x 0 = 0 ∧ P.action F G T x = 0 := by
  have tp := v.pos
  obtain ⟨size,hn,_⟩ := bounds v hx
  obtain ⟨inner,crit⟩ := inner (T := T) (P := P) (f := f) (g := g) tp
    (show Tangent _ x from ⟨zero 1,zero 2⟩)
  rcases hn.eq_or_lt with z|p
  · obtain ⟨eq,uz⟩ := zero_height (F := F) (G := G) P T x z.symm crit
    have lower := (between v x).2
    rw [eq,max_self] at lower
    refine ⟨le_antisymm ?_ (hx 0).1,uz⟩
    by_contra! xp
    have pt := (mul_pos tp xp).trans_le lower
    rw [← z,eq,sub_zero] at inner
    linarith only [inner,nonnegative_height hf (P.right T x),(hg.2 _ pt).1]
  exfalso
  have n := zero 0
  simp [gradient,tp.ne'] at n
  have out : f (P.left T x)+g (P.right T x) = terrainH T x := by
    unfold leftChange rightChange at n
    linarith only [n,inner]
  obtain ⟨a,b⟩ := normal_split inner crit
  rw [out,sub_self,mul_zero] at a b
  obtain ⟨s,t⟩ := lt_min_iff.mp (genuine_inner_depths hf hg p inner a.ge b.ge)
  have sl := (max_le_iff.mp size).1
  have tr := (max_le_iff.mp size).2
  apply outer_no_zero w (s := P.left T x) (t := P.right T x)
  · exact ⟨⟨(p.trans s).le,by linarith only [sl,tl,tp]⟩,
      ⟨(p.trans t).le,by linarith only [tr,tl,tp]⟩,add_pos (p.trans s) (p.trans t)⟩
  · rw [out]; exact a
  rw [out]; exact b

private theorem inner_bound {s : ℝ} (hf : InCone f) (a : s ≤ 3*T) (tp : 0 < T) :
    f (s-2*T) ≤ T := by
  rcases le_or_gt (s-2*T) 0 with n|p
  · rw [hf.1 _ n]; exact tp.le
  linarith only [a,(hf.2 _ p).2]

private theorem blocked (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (v : P.Valid T)
    (tl : 6*T ≤ L) (hx : x ∈ domain)
    (l : 0 < x 2) (r : x 2 < 1) (up : 0 < P.action F G T x)
    (blk : Lattice.Blocked (P.gradient f g T) x) :
    x 0 = 1 ∧ Tangent (P.gradient f g T) x ∧ 0 < P.gradient f g T x 0 := by
  have tp := v.pos
  have d := le_antisymm ((blk 2).1 r) ((blk 2).2 l)
  have crit := d
  simp [gradient,tp.ne'] at crit
  obtain ⟨size,hn,_⟩ := bounds v hx
  have hp : 0 < terrainH T x := hn.lt_of_ne (fun z =>
    up.ne' (zero_height (F := F) (G := G) P T x z.symm crit).2)
  have one := pos_of_mul_pos_right hp (by positivity : 0 ≤ 2*T)
  have oneLt : x 1 < 1 := by
    rcases (hx 1).2.eq_or_lt with eq|lt
    · have h : terrainH T x = 2*T := by simp [terrainH,eq]
      have a := (max_le_iff.mp size).1
      have b := (max_le_iff.mp size).2
      have n := (blk 1).2 one
      simp only [gradient,show (1 : Axis) ≠ 0 by decide,if_false,if_true,h] at n
      have lb := nonneg_of_mul_nonneg_right n (by positivity : 0 < 2*T)
      have hit := (between v x).1.trans (mul_le_of_le_one_right tp.le (hx 0).2)
      rcases min_le_iff.mp hit with lft|rgt
      · rw [hf.1 _ (by linarith only [lft,tp])] at lb
        linarith only [lb,inner_bound hg b tp,tp]
      rw [hg.1 _ (by linarith only [rgt,tp])] at lb
      linarith only [lb,inner_bound hf a tp,tp]
    exact lt
  have tz : Tangent (P.gradient f g T) x :=
    ⟨le_antisymm ((blk 1).1 oneLt) ((blk 1).2 one),d⟩
  have xp : 0 < x 0 := by
    by_contra! n
    have eq := le_antisymm n (hx 0).1
    obtain ⟨lo,hi⟩ := between v x
    rw [eq,mul_zero] at lo hi
    obtain ⟨an,ah⟩ := v.range (terrainShift T x)
    rcases lt_trichotomy (P.left T x) (P.right T x) with lt|e|gt
    · rw [min_eq_left lt.le] at lo
      rw [max_eq_right lt.le] at hi
      exact (bottom_right hf hg hi lo lt hn an ah).ne' crit
    · rw [e,min_self] at lo
      have inner := (inner tp tz).1
      rw [e,hf.1 _ (by linarith only [lo,hp]),hg.1 _ (by linarith only [lo,hp])] at inner
      linarith only [hp,inner]
    rw [min_eq_right gt.le] at lo
    rw [max_eq_left gt.le] at hi
    exact (bottom_left hf hg hi lo gt hn an ah).ne crit
  have pos := ((blk 0).2 xp).lt_of_ne (by
    intro z
    have all : ∀ i, P.gradient f g T x i = 0 := by
      intro i
      fin_cases i
      · exact z.symm
      · exact tz.1
      exact tz.2
    exact xp.ne' (critical (F := F) (G := G) w hf hg v tl hx all).1)
  exact ⟨le_antisymm (hx 0).2 (le_of_not_gt fun t => not_le.mpr pos ((blk 0).1 t)),tz,pos⟩

theorem regular (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (v : P.Valid T) (tl : 6*T ≤ L) :
    RegularBox (P.action F G T) (P.gradient f g T) where
  cont := action_cont e j T v.u_cont
  slopes := slopes cf cg T v.u_cont v.cont
  edges := edges_of_deriv (deriv e j v.deriv)
  critical _ hx := critical w hf hg v tl hx
  left _ hx u := ⟨(show 0 < 16*T^2 by have := v.pos; positivity).trans_le
      (uniform_ends hf hg e j v hx (.inl u)),(side hf hg v hx).1 u⟩
  right _ hx u := ⟨(show 0 < 16*T^2 by have := v.pos; positivity).trans_le
      (uniform_ends hf hg e j v hx (.inr u)),(side hf hg v hx).2 u⟩
  blocked _ hx := blocked w hf hg v tl hx

end SquarePeg.ArcReturn.PairedDepths.ShiftChart
end
