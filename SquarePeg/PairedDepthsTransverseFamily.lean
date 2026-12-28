import SquarePeg.PairedDepthsMovingStrip

/-! # A transverse continuum joining the two gap equations -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set ShiftLine
open scoped unitInterval

/-- At common zeros of the two gaps the test must have the sign of
the first change, as long as that change is nonzero. -/
def SeparatesSigns (f g : ℝ → ℝ) (Ψ : DepthTriple → ℝ) : Prop :=
  ∀ D s t h, FixedShiftStationary f g D s t h →
    leftChange f s t h ≠ 0 → 0 < leftChange f s t h * Ψ (s,t,h)

structure TransverseFamily (f g : ℝ → ℝ) (Ψ : DepthTriple → ℝ)
    (L D : ℝ) (K : Set DepthTriple) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  marks : ∀ p ∈ K, 0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1 ∧ cutoff p < L ∧ p.2.1-p.1 = D
  test : ∀ p ∈ K, Ψ p = 0
  nonpos : ∀ p ∈ K, outerGap f g p ≤ 0
  disjoint : ∀ p ∈ K, outerGap f g p = 0 → retreatGap f g p.1 p.2.1 p.2.2 ≠ 0
  inner : ∃ p ∈ K, retreatGap f g p.1 p.2.1 p.2.2 = 0
  outer : ∃ p ∈ K, outerGap f g p = 0

variable {f g : ℝ → ℝ} {Ψ : DepthTriple → ℝ} {s t h H T L : ℝ}

theorem SeparatesSigns.at_root (sep : SeparatesSigns f g Ψ)
    (hf : InCone f) (hg : InCone g)
    {tag : ℝ → ℝ} (lab : RootLabel (A f g s t) (B f g s t) h H tag)
    (dep : H < min s t) (y : Icc h H)
    (root : outerGap f g (placement f g s t y) = 0) :
    0 < tag y * Ψ (placement f g s t y) := by
  have z := (placement_gap f g s t y).symm.trans root
  have a := lab.agree _ y.property z
  have eq := (values f g s t y).1
  have ne := right_ne_zero_of_mul a.ne'
  have p := sep _ _ _ _ (stationary hf hg (y.property.2.trans_lt dep) z)
    (eq.symm.trans_ne ne)
  rw [← eq] at p
  change 0 < A f g s t y * Ψ (placement f g s t y) at p
  have pos := mul_pos a p
  rw [show tag y * A f g s t y * (A f g s t y * Ψ (placement f g s t y)) =
    tag y * Ψ (placement f g s t y) * (A f g s t y)^2 by ring] at pos
  exact pos_of_mul_pos_left pos (sq_nonneg _)

theorem ShiftLine.transverse (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (size : max s t ≤ 2*T) (tl : 6*T ≤ L) (hh : h < H)
    (lo : NonnegativeInner f g (s,t,h)) (hi : NonnegativeInner f g (s,t,H))
    (gap : H < f s + g t) (lab : Labelled f g s t h H)
    (cΨ : Continuous Ψ) (sep : SeparatesSigns f g Ψ) :
    ∃ K, TransverseFamily f g Ψ (6*T) (t-s) K ∧
      K ⊆ range (move (h := h) (H := H) f g s t) := by
  obtain ⟨tag,lab,opp⟩ := lab
  let Y := Icc h H
  haveI : ConnectedSpace Y := isConnected_iff_connectedSpace.mp (isConnected_Icc hh.le)
  let a : Y := ⟨h,left_mem_Icc.mpr hh.le⟩
  let b : Y := ⟨H,right_mem_Icc.mpr hh.le⟩
  let Z := move (h := h) (H := H) f g s t
  let G := fun x => -outerGap f g (Z x)
  have cz : Continuous Z := move_cont cf cg _ _ _ _
  have cG : Continuous G := by unfold G outerGap; fun_prop
  have bot (y : Y) : G (0,y) < 0 := by
    unfold G Z
    rw [move_start]
    exact neg_neg_of_pos (sub_pos.mpr (y.property.2.trans_lt gap))
  have edge (r : I) : G (r,a) < 0 ∧ G (r,b) < 0 := by
    unfold G Z
    rw [move_fixed (y := a) lo.inner,move_fixed (y := b) hi.inner]
    exact ⟨neg_neg_of_pos (sub_pos.mpr (hh.trans gap)),neg_neg_of_pos (sub_pos.mpr gap)⟩
  have avoid (y : Y) (g0 : G (1,y) ≤ 0) : tag y ≠ 0 := by
    unfold G Z at g0
    rw [move_end,placement_gap] at g0
    exact lab.nz _ y.property (neg_nonpos.mp g0)
  have agree (y : Y) (g0 : G (1,y) = 0) : 0 < tag y * Ψ (Z (1,y)) := by
    unfold G Z at g0
    unfold Z
    rw [move_end,neg_eq_zero] at g0
    rw [move_end]
    exact sep.at_root hf hg lab hi.depth y g0
  obtain ⟨C,ck,cn,k,⟨x,hx,x1⟩,y,hy,y0⟩ := transverse_strip G (Ψ ∘ Z)
    (fun z : Y => tag z) cG (cΨ.comp cz) (lab.cont.comp continuous_subtype_val)
    a b bot edge opp avoid agree
  refine ⟨Z '' C,⟨ck.image cz,cn.image _ cz.continuousOn,?_,?_,?_,?_,?_,?_⟩,
    image_subset_range _ _⟩
  · rintro _ ⟨u,_,rfl⟩
    obtain ⟨p,d,m,j,_⟩ := move_marks hf hg size lo.pos hi.depth u
    exact ⟨p,d,m,j⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact (k u hu).2
  · rintro _ ⟨u,hu,rfl⟩
    exact neg_nonneg.mp (k u hu).1
  · rintro _ ⟨u,hu,rfl⟩ ext int
    obtain ⟨p,d,m,j,_⟩ := move_marks hf hg size lo.pos hi.depth u
    let v := Z u
    have st : FixedShiftStationary f g (t-s) v.1 v.2.1 v.2.2 :=
      ⟨j,p,d,sub_eq_zero.mp ext,by
        change v.2.2 - f (v.1-v.2.2) - g (v.2.1-v.2.2) = 0 at int
        linarith only [int]⟩
    have ne : leftChange f v.1 v.2.1 v.2.2 ≠ 0 := by
      intro h0
      obtain ⟨l,r⟩ := max_le_iff.mp (show max v.1 v.2.1 ≤ L from m.le.trans tl)
      obtain ⟨l',r'⟩ := lt_min_iff.mp (st.pos.trans st.depth)
      apply outer_no_zero (s := v.1) (t := v.2.1) w
        ⟨⟨l'.le,l⟩,⟨r'.le,r⟩,add_pos l' r'⟩
      · rwa [st.outer]
      rw [st.outer]
      linarith only [h0,st.opposite]
    have q := sep _ _ _ _ st ne
    exact (right_ne_zero_of_mul q.ne') (k u hu).2
  · refine ⟨Z x,mem_image_of_mem _ hx,?_⟩
    rw [show retreatGap f g (Z x).1 (Z x).2.1 (Z x).2.2 = _ from move_inner f g s t x,x1]
    simp
  exact ⟨Z y,mem_image_of_mem _ hy,neg_eq_zero.mp y0⟩

end SquarePeg.ArcReturn.PairedDepths
end
