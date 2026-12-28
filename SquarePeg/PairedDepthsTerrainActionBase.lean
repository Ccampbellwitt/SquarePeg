import SquarePeg.PairedDepthsTerrain

/-! # The smooth outer cut in cube coordinates -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

def terrainShift (T : ℝ) (x : Vec) := 12*T*(x 2-1/2)
def terrainH (T : ℝ) (x : Vec) := 2*T*x 1
def terrainT (T ε : ℝ) (x : Vec) := T*x 0 - smoothOffset (terrainShift T x) ε
def terrainS (T ε : ℝ) (x : Vec) := terrainT T ε x - terrainShift T x
def terrainPoint (T ε : ℝ) (x : Vec) : DepthTriple :=
  (terrainS T ε x,terrainT T ε x,terrainH T x)

def terrainU (F G : ℝ → ℝ) (T ε : ℝ) (x : Vec) :=
  jointMass F G (terrainS T ε x) (terrainT T ε x) (terrainH T x) +
    (terrainShift T x ^ 2 - terrainH T x ^ 2)/2

def terrainD (f g : ℝ → ℝ) (T ε : ℝ) (x : Vec) : Vec :=
  let s := terrainS T ε x
  let t := terrainT T ε x
  let h := terrainH T x
  fun i => if i = 0 then T * (leftChange f s t h + rightChange g s t h)
    else if i = 1 then 2*T*(f (s-h)+g (t-h)-h)
    else 12*T*tangentGap f g s t h (smoothWeight (terrainShift T x) ε)

theorem terrain_point_cont (T ε : ℝ) : Continuous (terrainPoint T ε) := by
  unfold terrainPoint terrainS terrainT terrainH terrainShift smoothOffset
  fun_prop

variable {f g F G : ℝ → ℝ} {T ε s t h y : ℝ} {x : Vec}

theorem terrain_diff (T ε : ℝ) (x : Vec) :
    terrainT T ε x - terrainS T ε x = terrainShift T x := by
  unfold terrainS
  ring

theorem terrain_top (T ε : ℝ) (x : Vec) :
    terrainT T ε x = T*x 0 - smoothOffset (terrainT T ε x - terrainS T ε x) ε := by
  rw [terrain_diff]
  rfl

theorem terrain_between (ep : 0 < ε) (top : t = y - smoothOffset (t-s) ε) :
    min s t ≤ y ∧ y ≤ max s t := by
  refine ⟨?_,(smooth_cut ep top).1⟩
  have a : ε ≤ Real.sqrt ((t-s)^2 + ε^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (t-s)]
  unfold smoothOffset at top
  linarith only [top,a,min_le_left s t,min_le_right s t]

theorem terrain_bounds (ep : 0 < ε) (et : ε < T) (hx : x ∈ domain) :
    max (terrainS T ε x) (terrainT T ε x) ≤ T+ε/2 ∧
    0 ≤ terrainH T x ∧ terrainH T x ≤ 2*T := by
  have tp := ep.trans et
  unfold terrainH
  refine ⟨?_,mul_nonneg (by positivity) (hx 1).1,?_⟩
  · have h := mul_le_of_le_one_right tp.le (hx 0).2
    linarith only [h,(smooth_cut ep (terrain_top T ε x)).2]
  · exact mul_le_of_le_one_right (by positivity) (hx 1).2

theorem terrain_inner (tp : 0 < T) (tz : Tangent (terrainD f g T ε) x) :
    f (terrainS T ε x-terrainH T x)+g (terrainT T ε x-terrainH T x) = terrainH T x ∧
    tangentGap f g (terrainS T ε x) (terrainT T ε x) (terrainH T x)
      (smoothWeight (terrainShift T x) ε) = 0 := by
  obtain ⟨a,b⟩ := tz
  simp [terrainD,tp.ne'] at a b
  exact ⟨sub_eq_zero.mp a,b⟩

theorem terrain_outer (tp : 0 < T) (tz : Tangent (terrainD f g T ε) x)
    (pos : 0 < terrainD f g T ε x 0) :
    terrainH T x < f (terrainS T ε x) + g (terrainT T ε x) := by
  simp only [terrainD,if_true] at pos
  have v := pos_of_mul_pos_right pos tp.le
  have j := (terrain_inner tp tz).1
  unfold leftChange rightChange at v
  linarith only [j,v]

theorem terrain_tangent (hf : InCone f) (hg : InCone g) (ep : 0 < ε) (et : ε < T)
    (hx : x ∈ domain) (tz : Tangent (terrainD f g T ε) x)
    (pos : 0 < terrainD f g T ε x 0) :
    0 < x 0 ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 ∧
    NonnegativeInner f g (terrainPoint T ε x) ∧ T*x 0 ≤ cutoff (terrainPoint T ε x) ∧
    cutoff (terrainPoint T ε x) ≤ 2*(T*x 0) := by
  have tp := ep.trans et
  obtain ⟨inner,crit⟩ := terrain_inner tp tz
  have outer := terrain_outer tp tz pos
  obtain ⟨size,hn,_⟩ := terrain_bounds ep et hx
  obtain ⟨an,ah⟩ := (weight_control (terrainShift T x) ep).1
  have hp := hn.lt_of_ne (by
    intro e
    rw [← e,sub_zero,sub_zero] at inner
    linarith only [outer,e,inner])
  obtain ⟨dep,l,r⟩ := outer_cut_geometry hf hg hp an ah inner outer crit
  have sm := terrain_between ep (terrain_top T ε x)
  have sp := hp.trans_le (dep.le.trans (min_le_left _ _))
  have tpos := hp.trans_le (dep.le.trans (min_le_right _ _))
  have bound : terrainH T x < T*x 0 := dep.trans_le sm.1
  have y := hp.trans bound
  refine ⟨pos_of_mul_pos_right y tp.le,?_,?_,⟨hp,dep,inner,l,r⟩,sm.2,?_⟩
  · unfold terrainH at hp bound
    exact ⟨pos_of_mul_pos_right hp (by positivity),
      (mul_lt_mul_left (show 0 < 2*T by positivity)).mp
        (by linarith only [tp,bound,mul_le_of_le_one_right tp.le (hx 0).2])⟩
  · have d := terrain_diff T ε x
    unfold terrainShift at d
    have u := (max_le_iff.mp size).1
    have v := (max_le_iff.mp size).2
    constructor
    · apply (mul_lt_mul_left tp).mp
      linarith only [d,u,tpos,et,tp]
    apply (mul_lt_mul_left tp).mp
    linarith only [d,v,sp,et,tp]
  change max (terrainS T ε x) (terrainT T ε x) ≤ _
  unfold leftChange at l
  unfold rightChange at r
  rcases le_total (terrainS T ε x) (terrainT T ε x) with a|a
  · rw [max_eq_right a]
    rw [min_eq_left a] at sm
    linarith only [l,sm.1,(hf.2 _ sp).2,nonnegative_height hf (terrainS T ε x-terrainH T x)]
  rw [max_eq_left a]
  rw [min_eq_right a] at sm
  linarith only [r,sm.1,(hg.2 _ tpos).2,nonnegative_height hg (terrainT T ε x-terrainH T x)]

end SquarePeg.ArcReturn.PairedDepths
end
