import SquarePeg.PairedDepthsRule

/-!
# Opposite signs on the same maximum-depth cut

At a prescribed T the negative family obeys the same switch convention
as the positive exit. The two retained equations are q = 0 and the
tangential condition. An exit may have a different shift or retreat.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

abbrev DepthTriple := ℝ × ℝ × ℝ

variable {f g F G : ℝ → ℝ} {L s t h u T : ℝ}

/-- The stronger shared-depth premise includes (3) as well as (2). -/
structure ExitAt (f g F G : ℝ → ℝ) (T s t h u : ℝ) : Prop where
  cut : max s t = T
  depth : h < min s t
  short : 0 < u
  bound : u ≤ h
  outer : h < f s + g t
  inner : f (s-h)+g (t-h) = h
  integral : jointMass F G s t u ≤ (u^2-(t-s)^2)/2
  left : 0 ≤ leftChange f s t h
  right : 0 ≤ rightChange g s t h
  rule : ContactRule (t-s) (leftChange f s t h) (rightChange g s t h)

def SharedExits (f g F G : ℝ → ℝ) (S : ℝ) : Prop :=
  ∀ T ∈ Ioc 0 S, ∃ s t h u, ExitAt f g F G T s t h u

theorem SharedExits.cuts (d : SharedExits f g F G L) : PairedCuts f g F G L := by
  intro T hT
  obtain ⟨s,t,h,u,e⟩ := d T hT
  exact ⟨s,t,h,u,e.cut,e.depth,e.short,e.bound,e.outer,e.inner,e.integral⟩

def cutLeft (T : ℝ) (z : ℝ) := T - max z 0
def cutRight (T : ℝ) (z : ℝ) := T - max (-z) 0

theorem cut_coordinates (hT : T ∈ Ioc 0 L) {z : ℝ} (hz : z ∈ Icc (-T) T) :
    (cutLeft T z,cutRight T z) ∈ chart L ∧
    max (cutLeft T z) (cutRight T z) = T ∧ cutRight T z-cutLeft T z = z := by
  unfold cutLeft cutRight chart
  rcases le_total 0 z with e|e
  · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),sub_zero,
      max_eq_right (sub_le_self _ e)]
    exact ⟨⟨⟨sub_nonneg.mpr hz.2,(sub_le_self _ e).trans hT.2⟩,⟨hT.1.le,hT.2⟩,
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr hz.2) hT.1⟩,rfl,sub_sub_cancel _ _⟩
  rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e),sub_zero,
    max_eq_left (sub_le_self _ (neg_nonneg.mpr e))]
  have n : 0 ≤ T - -z := by linarith [hz.1]
  exact ⟨⟨⟨hT.1.le,hT.2⟩,⟨n,(sub_le_self _ (neg_nonneg.mpr e)).trans hT.2⟩,
    add_pos_of_pos_of_nonneg hT.1 n⟩,rfl,by ring⟩

theorem cutoff_family
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (hT : T ∈ Ioc 0 L) :
    ∃ K : Set (Icc (-T) T × I),
      ContactFamily f g L (fun y : Icc (-T) T => cutLeft T y) (fun y => cutRight T y) K := by
  haveI : PreconnectedSpace (Icc (-T) T) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have le := neg_le_self hT.1.le
  let a : Icc (-T) T := ⟨-T,left_mem_Icc.mpr le⟩
  let b : Icc (-T) T := ⟨T,right_mem_Icc.mpr le⟩
  have a₁ : cutLeft T a = T := by simp [cutLeft,a,max_eq_right (neg_nonpos.mpr hT.1.le)]
  have a₂ : cutRight T a = 0 := by simp [cutRight,a,max_eq_left hT.1.le]
  have b₁ : cutLeft T b = 0 := by simp [cutLeft,b,max_eq_left hT.1.le]
  have b₂ : cutRight T b = T := by simp [cutRight,b,max_eq_right (neg_nonpos.mpr hT.1.le)]
  refine contact_family w hf hg cf cg (by unfold cutLeft; fun_prop)
    (by unfold cutRight; fun_prop) (fun x => (cut_coordinates hT x.property).1)
    (a := a) (b := b) (a₁.symm ▸ hT.1) (b₂.symm ▸ hT.1) ?_ ?_
  · intro y hy
    simp only [a₁,a₂,leftChange]
    rcases le_or_gt (T-y) 0 with n|p
    · linarith [hf.1 _ n,hT.1,nonnegative_height hf T]
    linarith [(hf.2 _ p).2,nonnegative_height hf T]
  intro y hy
  simp only [b₁,b₂,rightChange]
  rcases le_or_gt (T-y) 0 with n|p
  · linarith [hg.1 _ n,hT.1,nonnegative_height hg T]
  linarith [(hg.2 _ p).2,nonnegative_height hg T]

structure NegativeAt (f g : ℝ → ℝ) (L T s t h : ℝ) : Prop extends Genuine f g L s t h where
  cut : max s t = T
  inside : h ≤ f (s-h)+g (t-h)
  rule : ContactRule (t-s) (leftChange f s t h) (rightChange g s t h)

theorem NegativeAt.strict (d : NegativeAt f g L T s t h) :
    leftChange f s t h + rightChange g s t h < 0 := strict_sum d.toGenuine d.inside

theorem NegativeAt.outside (d : NegativeAt f g L T s t h) (inner : f (s-h)+g (t-h) = h) :
    f s+g t < h := by
  have j := d.strict
  unfold leftChange rightChange at j
  linarith

theorem negative_cutoff
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (hT : T ∈ Ioc 0 L) :
    ∃ C : Set DepthTriple, IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, NegativeAt f g L T p.1 p.2.1 p.2.2) ∧
      (∃ p ∈ C, f p.1+g p.2.1 = p.2.2) ∧
      ∃ q ∈ C, f (q.1-q.2.2)+g (q.2.1-q.2.2) = q.2.2 := by
  obtain ⟨K,d⟩ := cutoff_family w hf hg cf cg hT
  let X := Icc (-T) T
  let S := fun x : X => cutLeft T x
  let U := fun x : X => cutRight T x
  have cs : Continuous S := by unfold S cutLeft; fun_prop
  have cu : Continuous U := by unfold U cutRight; fun_prop
  let H := gapAt f g L S U
  let pair := fun p : X × I => (S p.1,U p.1,H p)
  have ch : Continuous H := gap_cont cf cg cs cu L
  have cp : Continuous pair := by unfold pair; fun_prop
  obtain ⟨D,sd,kd,nd,all,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ :=
    d.by_rule cf cg cs cu (E := fun y => U y.1 - S y.1) (by fun_prop)
  refine ⟨pair '' D,kd.image cp,nd.image _ cp.continuousOn,?_,
    ⟨pair p,⟨p,hp,rfl⟩,ep⟩,⟨pair q,⟨q,hq,rfl⟩,eq⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨d.genuine _ (sd hy),(cut_coordinates hT y.1.property).2.1,(all y hy).1,(all y hy).2⟩

/-- The same inner equation and short-side contact rule on both
sides. At a tie the signs must agree to use this test. -/
structure CommonLevel (f g : ℝ → ℝ) (T : ℝ) (p : DepthTriple) : Prop where
  cut : max p.1 p.2.1 = T
  pos : 0 < p.2.2
  depth : p.2.2 < min p.1 p.2.1
  inner : f (p.1-p.2.2)+g (p.2.1-p.2.2) = p.2.2
  rule : ContactRule (p.2.1-p.1) (leftChange f p.1 p.2.1 p.2.2)
    (rightChange g p.1 p.2.1 p.2.2)
  tie : p.1 = p.2.1 → 0 ≤ leftChange f p.1 p.2.1 p.2.2 * rightChange g p.1 p.2.1 p.2.2

def outerGap (f g : ℝ → ℝ) (p : DepthTriple) := f p.1+g p.2.1-p.2.2

theorem ExitAt.level (d : ExitAt f g F G T s t h u) : CommonLevel f g T (s,t,h) :=
  ⟨d.cut,d.short.trans_le d.bound,d.depth,d.inner,d.rule,fun _ => mul_nonneg d.left d.right⟩

theorem NegativeAt.level (d : NegativeAt f g L T s t h) (eq : f (s-h)+g (t-h) = h) :
    CommonLevel f g T (s,t,h) :=
  ⟨d.cut,d.pos,d.depth,eq,d.rule,fun _ => mul_nonneg_of_nonpos_of_nonpos d.left d.right⟩

/-- On each shared cut the full negative connection and the positive
exit share a cutoff, inner equation and switch convention. -/
theorem opposite_at_cut
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g)
    (hT : T ∈ Ioc 0 L) (d : ExitAt f g F G T s t h u) :
    CommonLevel f g T (s,t,h) ∧ 0 < outerGap f g (s,t,h) ∧
    ∃ C : Set DepthTriple, IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, NegativeAt f g L T p.1 p.2.1 p.2.2) ∧
      (∃ p ∈ C, outerGap f g p = 0) ∧
      ∃ q ∈ C, CommonLevel f g T q ∧ outerGap f g q < 0 := by
  obtain ⟨C,k,n,all,⟨p,hp,e⟩,⟨q,hq,j⟩⟩ := negative_cutoff w hf hg cf cg hT
  exact ⟨d.level,sub_pos.mpr d.outer,C,k,n,all,⟨p,hp,sub_eq_zero.mpr e⟩,
    q,hq,(all q hq).level j,sub_neg.mpr ((all q hq).outside j)⟩

theorem CommonLevel.contact {p : DepthTriple} (d : CommonLevel f g T p)
    (zero : outerGap f g p = 0) : leftChange f p.1 p.2.1 p.2.2 = 0 := by
  have sum : leftChange f p.1 p.2.1 p.2.2 + rightChange g p.1 p.2.1 p.2.2 = 0 := by
    unfold leftChange rightChange
    unfold outerGap at zero
    linarith only [zero,d.inner]
  rcases lt_trichotomy p.1 p.2.1 with e|e|e
  · exact d.rule.1 (sub_pos.mpr e)
  · have lr : rightChange g p.1 p.2.1 p.2.2 = -leftChange f p.1 p.2.1 p.2.2 := by
      linarith only [sum]
    have y := d.tie e
    rw [lr] at y
    nlinarith only [y]
  linarith only [sum,d.rule.2 (sub_neg.mpr e)]

/-- Sufficient continuation criterion. The connected set here must
preserve the inner equation and the switch, including the tie test. -/
theorem square_of_common_level {Γ : Set ℂ} {o d : ℂ} (nd : d ≠ 0)
    (upper : ∀ y ∈ Ioc 0 L, o+d*coords y (g y) ∈ Γ)
    (lower : ∀ y ∈ Ioc 0 L, o+d*coords y (-f y) ∈ Γ)
    (cf : Continuous f) (cg : Continuous g) (tl : T ≤ L)
    {C : Set DepthTriple} (nc : IsPreconnected C)
    (level : ∀ p ∈ C, CommonLevel f g T p)
    (lo : ∃ p ∈ C, outerGap f g p ≤ 0) (hi : ∃ q ∈ C, 0 ≤ outerGap f g q) :
    Exchange.HasCenteredSquare Γ := by
  obtain ⟨p,hp,a⟩ := lo
  obtain ⟨q,hq,b⟩ := hi
  have c : Continuous (outerGap f g) := by unfold outerGap; fun_prop
  obtain ⟨z,hz,e⟩ := nc.intermediate_value hp hq c.continuousOn
    (show 0 ∈ Icc (outerGap f g p) (outerGap f g q) from ⟨a,b⟩)
  have v := level _ hz
  have m := max_le_iff.mp (v.cut.trans_le tl)
  exact graph_square nd upper lower m.1 m.2 v.pos v.depth
    (sub_eq_zero.mp e) v.inner (v.contact e)

end SquarePeg.ArcReturn.PairedDepths
end
