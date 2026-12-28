import SquarePeg.PairedDepthsDoubleGaps

/-!
# No two ordered angular levels on the outer chart

Use the cuts t = f(S), 0 ≤ s ≤ S. Both depths are small at the
lower scale. The right edge stays strictly in the right half-plane.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

variable {f g : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {S t L a b : ℝ}

theorem far_positive (hf : InCone f) (hg : InCone g) (sp : 0 < S)
    (ht : t ≤ f S) : 0 < leftChange f S t (f S+g t) := by
  unfold leftChange
  rcases le_or_gt (S-(f S+g t)) 0 with neg|pos
  · rw [hf.1 _ neg]
    linarith only [sp,ht]
  linarith only [(hf.2 _ pos).2,(hf.2 _ sp).1,nonnegative_height hg t,ht]

theorem high_at_height (hf : InCone f) (hg : InCone g)
    (cφ : ContinuousOn φ (chart L)) (hS : S ∈ Ioc 0 L) (hi : b < φ (S,0))
    (level : ∀ p ∈ chart L, φ p = b →
      leftChange f p.1 p.2 (f p.1+g p.2) = 0) :
    b < φ (S,f S) := by
  have e := hf.2 _ hS.1
  have c : ContinuousOn (fun y => φ (S,y)) (Icc 0 (f S)) :=
    cφ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨⟨hS.1.le,hS.2⟩,⟨hy.1,hy.2.trans (e.2.le.trans hS.2)⟩,
        add_pos_of_pos_of_nonneg hS.1 hy.1⟩)
  by_contra! low
  obtain ⟨y,hy,eq⟩ := intermediate_value_Icc' e.1.le c (show b ∈ Icc _ _ from ⟨low,hi.le⟩)
  have m : (S,y) ∈ chart L := ⟨⟨hS.1.le,hS.2⟩,⟨hy.1,hy.2.trans (e.2.le.trans hS.2)⟩,
    add_pos_of_pos_of_nonneg hS.1 hy.1⟩
  exact (far_positive hf hg hS.1 hy.2).ne' (level _ m eq)

/-- The function may be an angle or its negative, so this rules
out both an extra positive turn and a negative turn. -/
theorem no_two_turns (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) (lp : 0 < L) (cφ : ContinuousOn φ (chart L)) (ab : a < b)
    (low : ∀ y ∈ Ioc 0 L, φ (0,y) < a)
    (high : ∀ y ∈ Ioc 0 L, b < φ (y,0))
    (south : ∀ p ∈ chart L, φ p = a → leftChange f p.1 p.2 (f p.1+g p.2) = 0 ∧
      rightChange g p.1 p.2 (f p.1+g p.2) < 0)
    (north : ∀ p ∈ chart L, φ p = b → leftChange f p.1 p.2 (f p.1+g p.2) = 0 ∧
      0 < rightChange g p.1 p.2 (f p.1+g p.2)) : False := by
  obtain ⟨δ,dp,sep⟩ := south_north_gap hf hg cf cg (hf.2 L lp).1 L
  let l := min δ L
  have pos : 0 < l := lt_min dp lp
  have ll : l ≤ L := min_le_right _ _
  let X := Icc l L
  haveI : ConnectedSpace X := isConnected_iff_connectedSpace.mp (isConnected_Icc ll)
  let v := fun p : X × I => p.1.val * p.2.val
  let T := fun p : X × I => f p.1.val
  let V := fun p => φ (v p,T p)
  have mem (y : X) : y.val ∈ Ioc 0 L := ⟨pos.trans_le y.property.1,y.property.2⟩
  have sz (p : X × I) : v p ∈ Icc 0 p.1.val :=
    ⟨mul_nonneg (mem p.1).1.le p.2.property.1,
      mul_le_of_le_one_right (mem p.1).1.le p.2.property.2⟩
  have ok (p : X × I) : (v p,T p) ∈ chart L := by
    have fp := hf.2 _ (mem p.1).1
    exact ⟨⟨(sz p).1,(sz p).2.trans p.1.property.2⟩,
      ⟨fp.1.le,fp.2.le.trans p.1.property.2⟩,add_pos_of_nonneg_of_pos (sz p).1 fp.1⟩
  have cv : Continuous v := by unfold v; fun_prop
  have ct : Continuous T := by unfold T; fun_prop
  have cV : Continuous V := cφ.comp_continuous (cv.prodMk ct) ok
  have left (y : X) : V (y,0) < a := by
    have fp := hf.2 _ (mem y).1
    simpa [V,v,T] using low _ ⟨fp.1,fp.2.le.trans y.property.2⟩
  have right (y : X) : b < V (y,1) := by
    simpa [V,v,T] using high_at_height hf hg cφ (mem y) (high _ (mem y))
      (fun p hp e => (north p hp e).1)
  obtain ⟨K,_,nk,hit,onto⟩ := ordered_levels cV ab left right
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp nk
  let s := fun k : K => v (k.val.1,k.val.2.1)
  let u := fun k : K => v (k.val.1,k.val.2.2)
  let t := fun k : K => f k.val.1.val
  have cs : Continuous s := by unfold s v; fun_prop
  have cu : Continuous u := by unfold u v; fun_prop
  have ctt : Continuous t := by unfold t; fun_prop
  have all (k : K) : SouthNorth f g (s k) (u k) (t k) := by
    obtain ⟨ord,ea,eb⟩ := hit k.val k.property
    have h := south _ (ok (k.val.1,k.val.2.1)) ea
    have j := north _ (ok (k.val.1,k.val.2.2)) eb
    exact ⟨(hf.2 _ (mem k.val.1).1).1,mul_lt_mul_of_pos_left
      (show k.val.2.1.val < k.val.2.2.val from ord) (mem k.val.1).1,h.1,h.2,j.1,j.2⟩
  let x : X := ⟨l,left_mem_Icc.mpr ll⟩
  let y : X := ⟨L,right_mem_Icc.mpr ll⟩
  obtain ⟨u₁,u₂,hu⟩ := onto x
  obtain ⟨v₁,v₂,hv⟩ := onto y
  exact sep s u t cs cu ctt all ⟨_,hu⟩ ⟨_,hv⟩ ((sz (x,u₁)).2.trans (min_le_left _ _))
    ((hf.2 _ pos).2.le.trans (min_le_left _ _)) (sz (y,v₁)) rfl

end SquarePeg.ArcReturn.PairedDepths
end
