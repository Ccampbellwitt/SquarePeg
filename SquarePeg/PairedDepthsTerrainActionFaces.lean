import SquarePeg.PairedDepthsTerrainActionDeriv

/-! # Critical points and boundary signs of the smoothed action -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set Lattice

variable {f g F G : ℝ → ℝ} {T ε L : ℝ} {x : Vec}

private theorem side_mass (hf : InCone f) (hg : InCone g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) (hx : x ∈ domain)
    (edge : x 2 = 0 ∨ x 2 = 1) : 0 < terrainU F G T ε x := by
  have tp := ep.trans et
  obtain ⟨_,hn,hh⟩ := terrain_bounds ep et hx
  have mf := monotone_of_hasDerivAt_nonneg (f' := f) e (nonnegative_height hf)
  have mg := monotone_of_hasDerivAt_nonneg (f' := g) j (nonnegative_height hg)
  unfold terrainU jointMass
  apply add_pos_of_nonneg_of_pos
  · exact add_nonneg (sub_nonneg.mpr (mf (sub_le_self _ hn)))
      (sub_nonneg.mpr (mg (sub_le_self _ hn)))
  have sq := pow_le_pow_left₀ hn hh 2
  unfold terrainShift
  rcases edge with u|u <;> rw [u] <;> linarith only [sq,sq_pos_of_pos tp]

private theorem terrain_side (hf : InCone f) (hg : InCone g)
    (ep : 0 < ε) (et : ε < T) (hx : x ∈ domain) :
    (x 2 = 0 → terrainD f g T ε x 2 < 0) ∧
    (x 2 = 1 → 0 < terrainD f g T ε x 2) := by
  have tp := ep.trans et
  obtain ⟨size,hn,_⟩ := terrain_bounds ep et hx
  obtain ⟨an,ah⟩ := (weight_control (terrainShift T x) ep).1
  have mx := (mul_nonneg tp.le (hx 0).1).trans (smooth_cut ep (terrain_top T ε x)).1
  have d := terrain_diff T ε x
  unfold terrainShift at d
  simp only [terrainD,show (2 : Axis) ≠ 0 by decide,show (2 : Axis) ≠ 1 by decide,if_false]
  constructor
  · intro z
    rw [z] at d
    have ts : terrainT T ε x < terrainS T ε x := by linarith only [d,tp]
    rw [max_eq_left ts.le] at size mx
    exact mul_neg_of_pos_of_neg (by positivity)
      (bottom_left hf hg mx (by linarith only [size,d,et,tp]) ts hn an ah)
  intro z
  rw [z] at d
  have st : terrainS T ε x < terrainT T ε x := by linarith only [d,tp]
  rw [max_eq_right st.le] at size mx
  exact mul_pos (by positivity)
    (bottom_right hf hg mx (by linarith only [size,d,et,tp]) st hn an ah)

private theorem terrain_zero_height (T ε : ℝ) (x : Vec)
    (z : terrainH T x = 0)
    (crit : tangentGap f g (terrainS T ε x) (terrainT T ε x) (terrainH T x)
      (smoothWeight (terrainShift T x) ε) = 0) :
    terrainS T ε x = terrainT T ε x ∧ terrainU F G T ε x = 0 := by
  unfold tangentGap leftChange rightChange at crit
  rw [z,sub_zero,sub_zero] at crit
  have eq : terrainS T ε x = terrainT T ε x := by linarith only [crit]
  refine ⟨eq,?_⟩
  have d := terrain_diff T ε x
  rw [eq,sub_self] at d
  simp [terrainU,jointMass,z,← d]

theorem terrain_critical (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (ep : 0 < ε) (et : ε < T)
    (tl : 6*T ≤ L) (hx : x ∈ domain) (zero : ∀ i, terrainD f g T ε x i = 0) :
    x 0 = 0 ∧ terrainU F G T ε x = 0 := by
  have tp := ep.trans et
  obtain ⟨size,hn,_⟩ := terrain_bounds ep et hx
  obtain ⟨inner,crit⟩ := terrain_inner (T := T) (ε := ε) (f := f) (g := g) tp
    (show Tangent _ x from ⟨zero 1,zero 2⟩)
  rcases hn.eq_or_lt with z|p
  · obtain ⟨eq,uz⟩ := terrain_zero_height (F := F) (G := G) T ε x z.symm crit
    have lower := (smooth_cut ep (terrain_top T ε x)).1
    rw [eq,max_self] at lower
    refine ⟨le_antisymm ?_ (hx 0).1,uz⟩
    by_contra! xp
    have pt := (mul_pos tp xp).trans_le lower
    rw [← z,eq,sub_zero] at inner
    linarith only [inner,nonnegative_height hf (terrainT T ε x),(hg.2 _ pt).1]
  exfalso
  have n := zero 0
  simp [terrainD,tp.ne'] at n
  have out : f (terrainS T ε x)+g (terrainT T ε x) = terrainH T x := by
    unfold leftChange rightChange at n
    linarith only [n,inner]
  obtain ⟨a,b⟩ := normal_split inner crit
  rw [out,sub_self,mul_zero] at a b
  obtain ⟨s,t⟩ := lt_min_iff.mp (genuine_inner_depths hf hg p inner a.ge b.ge)
  have sl := (max_le_iff.mp size).1
  have tr := (max_le_iff.mp size).2
  apply outer_no_zero w (s := terrainS T ε x) (t := terrainT T ε x)
  · exact ⟨⟨(p.trans s).le,by linarith only [sl,tl,et,tp]⟩,
      ⟨(p.trans t).le,by linarith only [tr,tl,et,tp]⟩,add_pos (p.trans s) (p.trans t)⟩
  · rw [out]; exact a
  rw [out]; exact b

private theorem terrain_blocked (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (ep : 0 < ε) (et : ε < T)
    (tl : 6*T ≤ L) (hx : x ∈ domain)
    (l : 0 < x 2) (r : x 2 < 1) (up : 0 < terrainU F G T ε x)
    (blk : Lattice.Blocked (terrainD f g T ε) x) :
    x 0 = 1 ∧ Tangent (terrainD f g T ε) x ∧ 0 < terrainD f g T ε x 0 := by
  have tp := ep.trans et
  have d := le_antisymm ((blk 2).1 r) ((blk 2).2 l)
  have crit := d
  simp [terrainD,tp.ne'] at crit
  obtain ⟨size,hn,_⟩ := terrain_bounds ep et hx
  have hp : 0 < terrainH T x := hn.lt_of_ne (fun z =>
    up.ne' (terrain_zero_height (F := F) (G := G) T ε x z.symm crit).2)
  have one := pos_of_mul_pos_right hp (by positivity : 0 ≤ 2*T)
  have oneLt : x 1 < 1 := by
    rcases (hx 1).2.eq_or_lt with eq|lt
    · have h : terrainH T x = 2*T := by simp [terrainH,eq]
      have a := (max_le_iff.mp size).1
      have b := (max_le_iff.mp size).2
      have n := (blk 1).2 one
      simp [terrainD,h,hf.1 (terrainS T ε x - 2*T) (by linarith only [a,et,tp]),
        hg.1 (terrainT T ε x - 2*T) (by linarith only [b,et,tp])] at n
      nlinarith only [n,sq_pos_of_pos tp]
    exact lt
  have tz : Tangent (terrainD f g T ε) x :=
    ⟨le_antisymm ((blk 1).1 oneLt) ((blk 1).2 one),d⟩
  have xp : 0 < x 0 := by
    by_contra! n
    have eq := le_antisymm n (hx 0).1
    obtain ⟨lo,hi⟩ := terrain_between ep (terrain_top T ε x)
    rw [eq,mul_zero] at lo hi
    obtain ⟨an,ah⟩ := (weight_control (terrainShift T x) ep).1
    rcases lt_trichotomy (terrainS T ε x) (terrainT T ε x) with lt|e|gt
    · rw [min_eq_left lt.le] at lo
      rw [max_eq_right lt.le] at hi
      exact (bottom_right hf hg hi lo lt hn an ah).ne' crit
    · rw [e,min_self] at lo
      have inner := (terrain_inner tp tz).1
      rw [e,hf.1 _ (by linarith only [lo,hp]),hg.1 _ (by linarith only [lo,hp])] at inner
      linarith only [hp,inner]
    rw [min_eq_right gt.le] at lo
    rw [max_eq_left gt.le] at hi
    exact (bottom_left hf hg hi lo gt hn an ah).ne crit
  have pos := ((blk 0).2 xp).lt_of_ne (by
    intro z
    have all : ∀ i, terrainD f g T ε x i = 0 := by
      intro i
      fin_cases i
      · exact z.symm
      · exact tz.1
      exact tz.2
    exact xp.ne' (terrain_critical (F := F) (G := G) w hf hg ep et tl hx all).1)
  exact ⟨le_antisymm (hx 0).2 (le_of_not_gt fun t => not_le.mpr pos ((blk 0).1 t)),tz,pos⟩

theorem terrain_regular (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ep : 0 < ε) (et : ε < T) (tl : 6*T ≤ L) :
    RegularBox (terrainU F G T ε) (terrainD f g T ε) where
  cont := terrain_cont e j T ε
  slopes := terrain_slopes cf cg T ep
  deriv := terrain_deriv e j T ep
  critical _ hx := terrain_critical w hf hg ep et tl hx
  left _ hx u := ⟨side_mass hf hg e j ep et hx (.inl u),(terrain_side hf hg ep et hx).1 u⟩
  right _ hx u := ⟨side_mass hf hg e j ep et hx (.inr u),(terrain_side hf hg ep et hx).2 u⟩
  blocked _ hx := terrain_blocked w hf hg ep et tl hx

end SquarePeg.ArcReturn.PairedDepths
end
