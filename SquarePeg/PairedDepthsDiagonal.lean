import SquarePeg.PairedDepthsSlices

/-!
# Equal drops in one connected part of one pair of record gaps

Only the outer lift is used. The inner equal drop is produced along
with the outer one in the same compact connected set. No continuity
of a chosen zero as a function of the split parameter is assumed.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set ForceComponent
open scoped unitInterval

variable {f g : ℝ → ℝ} {L s t h : ℝ} {θ η : I}

theorem shared_inner_bound (d : Genuine f g L s t h) (e : AtShares f g s t h θ η)
    (hi : halfShare ≤ η) : h ≤ f (s-h) + g (t-h) := by
  have hη : (1/2 : ℝ) ≤ (η : ℝ) := hi
  have j := (split_changes d e).2.2
  have n := mul_le_mul_of_nonneg_right hη d.gap.le
  unfold leftChange rightChange at j n
  linarith only [n,j]

theorem strict_sum (d : Genuine f g L s t h) (hb : h ≤ f (s-h) + g (t-h)) :
    leftChange f s t h + rightChange g s t h < 0 := by
  have e := d.gap
  unfold leftChange rightChange at e ⊢
  linarith only [e,hb]

variable {X : Type*} [MetricSpace X] {S T : X → ℝ} {K : Set (X × I)}

/-- Restrict to the part where the inner as well as the outer
residual is nonpositive. Both endpoint tests occur on that part. -/
theorem ContactFamily.negative_sweep (d : ContactFamily f g L S T K)
    (cf : Continuous f) (cg : Continuous g) (cs : Continuous S) (ct : Continuous T)
    {u : X × I → I} (cu : Continuous u) :
    ∃ D ⊆ K, IsCompact D ∧ IsConnected D ∧
      (∀ p ∈ D, let h := gapAt f g L S T p
                direction f g (S p.1) (T p.1) h (u p) ∧ h ≤ f (S p.1-h) + g (T p.1-h)) ∧
      (∃ p ∈ D, testAt f g L S T p (u p) 1) ∧
      ∃ p ∈ D, testAt f g L S T p (u p) halfShare := by
  obtain ⟨C,sc,kc,_,dir,hit⟩ := d.slice cf cg cs ct cu
  let H := gapAt f g L S T
  let A := fun p : X × I => leftChange f (S p.1) (T p.1) (H p)
  let B := fun p : X × I => rightChange g (S p.1) (T p.1) (H p)
  let Z := fun p : X × I => H p - (f (S p.1) + g (T p.1))
  have ch : Continuous H := gap_cont cf cg cs ct L
  have ca : Continuous A := by unfold A leftChange; fun_prop
  have cb : Continuous B := by unfold B rightChange; fun_prop
  have cz : Continuous Z := by unfold Z; fun_prop
  let M := {p ∈ C | H p ≤ f (S p.1-H p) + g (T p.1-H p)}
  have cm : IsClosed M := kc.isClosed.inter (isClosed_le ch (by fun_prop))
  have sub : M ⊆ C := fun _ v => v.1
  let R := fun (p : X × I) (_ η : I) => testAt f g L S T p (u p) (max halfShare η)
  have fm : Forces M R := by
    intro _ v _ cv
    obtain ⟨p,hp,e⟩ := hit (fun p => max halfShare (v p)) (continuous_const.max cv)
    exact ⟨p,⟨hp,shared_inner_bound (d.genuine p (sc hp)) e (le_max_left _ _)⟩,e⟩
  obtain ⟨D,sd,kd,nd,hd⟩ := component (R := R) (kc.of_isClosed_subset cm sub)
    (fun _ _ _ cv => shares_closed cm ca cb cz cu (continuous_const.max cv)) fm
  refine ⟨D,sd.trans (sub.trans sc),kd,nd,
    fun p hp => ⟨dir p (sub (sd hp)),(sd hp).2⟩,?_,?_⟩
  · obtain ⟨p,hp,e⟩ := hd (fun _ => 0) (fun _ => 1) continuous_const continuous_const
    exact ⟨p,hp,by simpa only [R,max_eq_right (show halfShare ≤ 1 from le_top)] using e⟩
  obtain ⟨p,hp,e⟩ := hd (fun _ => 0) (fun _ => halfShare) continuous_const continuous_const
  exact ⟨p,hp,by simpa only [R,max_self] using e⟩

theorem ContactFamily.negative_slice (d : ContactFamily f g L S T K)
    (cf : Continuous f) (cg : Continuous g) (cs : Continuous S) (ct : Continuous T)
    (θ : I) :
    ∃ D ⊆ K, IsCompact D ∧ IsConnected D ∧
      (∀ p ∈ D, let h := gapAt f g L S T p
                direction f g (S p.1) (T p.1) h θ ∧ h ≤ f (S p.1-h) + g (T p.1-h)) ∧
      (∃ p ∈ D, testAt f g L S T p θ 1) ∧
      ∃ p ∈ D, testAt f g L S T p θ halfShare := by
  exact d.negative_sweep cf cg cs ct (u := fun _ => θ) continuous_const

variable {a b : ℝ}

theorem diagonal_family
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g)
    (ha : a ∈ Ioc 0 L) (hb : b ∈ Ioc 0 L) (ra : RecordAt f a) (rb : RecordAt g b) :
    ∃ K : Set (Icc (min a b) (max a b) × I),
      ContactFamily f g L Subtype.val Subtype.val K := by
  let X := Icc (min a b) (max a b)
  let u : X := ⟨a,min_le_left _ _,le_max_left _ _⟩
  let v : X := ⟨b,min_le_right _ _,le_max_right _ _⟩
  haveI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  apply contact_family w hf hg cf cg continuous_subtype_val continuous_subtype_val
    (a := u) (b := v) _ ha.1 hb.1
  · exact fun _ e => past_left hf ra le_rfl e
  · exact fun _ e => past_right hg rb le_rfl e
  intro y
  have p := (lt_min ha.1 hb.1).trans_le y.property.1
  have m := y.property.2.trans (max_le ha.2 hb.2)
  exact ⟨⟨p.le,m⟩,⟨p.le,m⟩,add_pos p p⟩

/-- Coordinates are the actual outer and inner depths, in that order. -/
def EqualDrop (f g : ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Ioo (min a b) (max a b) ∧ 0 < p.2 ∧ p.2 < p.1 ∧
    f p.2 - f p.1 = g p.2 - g p.1 ∧ 0 < f p.2 - f p.1 ∧
    f p.1 + g p.1 ≤ p.1-p.2 ∧ p.1-p.2 ≤ f p.2 + g p.2

theorem drop_between (v : Genuine f g L s s h) (dir : direction f g s s h halfShare)
    (hb : h ≤ f (s-h)+g (s-h)) (m : s ∈ Icc (min a b) (max a b))
    (ra : RecordAt f a) (rb : RecordAt g b) :
    EqualDrop f g a b (s,s-h) := by
  have e := strict_sum v hb
  unfold direction at dir
  rw [show (halfShare : ℝ) = 1/2 from rfl] at dir
  unfold leftChange rightChange at e dir
  have sh : h < s := v.depth.trans_le (min_le_left _ _)
  have i := sub_pos.mpr sh
  have ls : s-h ≤ s := sub_le_self _ v.pos.le
  have na : s ≠ a := by
    rintro rfl
    linarith only [ra _ ⟨i.le,ls⟩,dir,e]
  have nb : s ≠ b := by
    rintro rfl
    linarith only [rb _ ⟨i.le,ls⟩,dir,e]
  have strict : s ∈ Ioo (min a b) (max a b) := by
    rcases le_total a b with ab|ba
    · rw [min_eq_left ab,max_eq_right ab] at m ⊢
      exact ⟨m.1.lt_of_ne na.symm,m.2.lt_of_ne nb⟩
    rw [min_eq_right ba,max_eq_left ba] at m ⊢
    exact ⟨m.1.lt_of_ne nb.symm,m.2.lt_of_ne na⟩
  exact ⟨strict,i,sub_lt_self _ v.pos,by dsimp; linarith only [e,dir],
    by dsimp; linarith only [e,dir],by dsimp; linarith only [v.outer],
    by dsimp; linarith only [hb]⟩

/-- Equations (7) and (8) on a common compact connected set, using
only the outer lift. The outer depth lies strictly between the records. -/
theorem joined_drops
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g)
    (ha : a ∈ Ioc 0 L) (hb : b ∈ Ioc 0 L) (ra : RecordAt f a) (rb : RecordAt g b) :
    ∃ C : Set (ℝ × ℝ), IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, EqualDrop f g a b p) ∧
      (∃ p ∈ C, p.1-p.2 = f p.1 + g p.1) ∧
      ∃ p ∈ C, p.1-p.2 = f p.2 + g p.2 := by
  obtain ⟨K,d⟩ := diagonal_family w hf hg cf cg ha hb ra rb
  obtain ⟨D,sd,kd,nd,all,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ :=
    d.negative_slice cf cg continuous_subtype_val continuous_subtype_val halfShare
  let X := Icc (min a b) (max a b)
  let H := gapAt f g L (Subtype.val : X → ℝ) Subtype.val
  let pair := fun z : X × I => (z.1.val,z.1.val-H z)
  have ch : Continuous H := gap_cont cf cg continuous_subtype_val continuous_subtype_val L
  have cp : Continuous pair := by unfold pair; fun_prop
  refine ⟨pair '' D,kd.image cp,nd.image _ cp.continuousOn,?_,⟨pair p,⟨p,hp,rfl⟩,?_⟩,
    ⟨pair q,⟨q,hq,rfl⟩,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact drop_between (d.genuine z (sd hz)) (all z hz).1 (all z hz).2 z.1.property ra rb
  · simp only [pair,sub_sub_cancel]
    exact (outer_share (d.genuine p (sd hp)) ep).1.symm
  simp only [pair,sub_sub_cancel]
  exact (inner_share (d.genuine q (sd hq)) eq).1.symm

/-- The negative deficit has a uniform margin on this carrier. -/
theorem drop_margin {C : Set (ℝ × ℝ)} (kc : IsCompact C) (nc : C.Nonempty)
    (cf : Continuous f) (all : ∀ p ∈ C, EqualDrop f g a b p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ C, ε ≤ p.2 ∧ ε ≤ p.1-p.2 ∧ ε ≤ f p.2-f p.1 := by
  let m := fun p : ℝ × ℝ => min p.2 (min (p.1-p.2) (f p.2-f p.1))
  have cm : Continuous m := by unfold m; fun_prop
  obtain ⟨p,hp,best⟩ := kc.exists_isMinOn nc cm.continuousOn
  obtain ⟨_,i,lt,_,e,_⟩ := all p hp
  refine ⟨m p,lt_min i (lt_min (sub_pos.mpr lt) e),?_⟩
  intro q hq
  simpa only [m,le_min_iff] using (show m p ≤ m q from best hq)

/-- A mixed equality inside the same component, with both endpoint
constraints strict at the same placement. -/
theorem mixed_drop {C : Set (ℝ × ℝ)} (nc : IsConnected C)
    (cf : Continuous f) (cg : Continuous g)
    (all : ∀ p ∈ C, EqualDrop f g a b p)
    (outer : ∃ p ∈ C, p.1-p.2 = f p.1+g p.1)
    (inner : ∃ q ∈ C, q.1-q.2 = f q.2+g q.2) :
    ∃ p ∈ C, f p.1+g p.2 = p.1-p.2 ∧ f p.2+g p.1 = p.1-p.2 ∧
      f p.1+g p.1 < p.1-p.2 ∧ p.1-p.2 < f p.2+g p.2 := by
  obtain ⟨p,hp,ep⟩ := outer
  obtain ⟨q,hq,eq⟩ := inner
  obtain ⟨_,_,_,a₁,b₁,_⟩ := all p hp
  obtain ⟨_,_,_,_,b₂,_⟩ := all q hq
  have c₁ : Continuous (fun p : ℝ × ℝ => p.1-p.2) := by fun_prop
  have c₂ : Continuous (fun p : ℝ × ℝ => f p.1+g p.2) := by fun_prop
  obtain ⟨r,hr,er⟩ := nc.isPreconnected.intermediate_value₂ hp hq
    c₁.continuousOn c₂.continuousOn
    (by linarith only [ep,a₁,b₁]) (by linarith only [eq,b₂])
  obtain ⟨_,_,_,u,v,_⟩ := all r hr
  change r.1-r.2 = f r.1+g r.2 at er
  exact ⟨r,hr,er.symm,by linarith only [er,u],
    by linarith only [er,u,v],by linarith only [er,v]⟩

end SquarePeg.ArcReturn.PairedDepths
end
