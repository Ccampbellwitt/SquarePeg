import SquarePeg.PairedDepthsExitBands
import SquarePeg.PairedDepthsLimit

/-!
# A repeated cutoff on separated classes

A compact graph projecting onto every scale must switch classes.
The projection forgets the shortened retreat before testing distinctness.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

/-- On a compact band that no continuum crosses, any compact subset
covering every level must meet two different classes at one level. -/
theorem switch_level {X : Type*} [MetricSpace X] {S K : Set X}
    {f : X → ℝ} {a b : ℝ} (ab : a ≤ b) (cf : Continuous f)
    (ks : IsCompact S) (kk : IsCompact K) (sub : K ⊆ S)
    (cover : Icc a b ⊆ f '' K)
    (sep : ∀ C ⊆ S, IsCompact C → IsConnected C →
      ∀ p ∈ C, ∀ q ∈ C, f p ≤ a → b ≤ f q → False) :
    ∃ t ∈ Ioo a b, ∃ p ∈ K, ∃ q ∈ K, f p = t ∧ f q = t ∧ p ≠ q ∧
      ∀ C ⊆ S, IsPreconnected C → p ∈ C → q ∈ C → False := by
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp ks
  let L : Set S := {z | f z.val ≤ a}
  let R : Set S := {z | b ≤ f z.val}
  have cl : IsClosed L := isClosed_le (cf.comp continuous_subtype_val) continuous_const
  have cr : IsClosed R := isClosed_le continuous_const (cf.comp continuous_subtype_val)
  obtain ⟨V,hv,vl,vr⟩ := (OuterArc.clopen_separation_iff cl cr).mpr (by
    intro x hx
    apply disjoint_left.mpr
    intro y hy hr
    apply sep (Subtype.val '' connectedComponent x) _
      (isClosed_connectedComponent.isCompact.image continuous_subtype_val)
      (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
      x.val ⟨x,mem_connectedComponent,rfl⟩ y.val ⟨y,hy,rfl⟩ hx hr
    rintro _ ⟨z,_,rfl⟩
    exact z.property)
  let A : Set X := Subtype.val '' V
  let B : Set X := Subtype.val '' Vᶜ
  have ca : IsClosed A := (hv.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cb : IsClosed B := (hv.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have split : S ⊆ A ∪ B := by
    intro x hx
    by_cases h : (⟨x,hx⟩ : S) ∈ V
    · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
    exact Or.inr ⟨⟨x,hx⟩,h,rfl⟩
  have apart : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy ((Subtype.ext e : y=x).symm ▸ hx)
  have left (x : X) (hx : x ∈ A) : f x < b := by
    rcases hx with ⟨y,hy,rfl⟩
    exact lt_of_not_ge fun h => disjoint_left.mp vr hy h
  have right (x : X) (hx : x ∈ B) : a < f x := by
    rcases hx with ⟨y,hy,rfl⟩
    exact lt_of_not_ge fun h => hy (vl h)
  have sur : Icc a b ⊆ (f '' (K ∩ A)) ∪ (f '' (K ∩ B)) := by
    intro t ht
    obtain ⟨z,hz,e⟩ := cover ht
    exact (split (sub hz)).imp (fun h => ⟨z,⟨hz,h⟩,e⟩) (fun h => ⟨z,⟨hz,h⟩,e⟩)
  have p₀ : a ∈ f '' (K ∩ A) := by
    refine (sur (left_mem_Icc.mpr ab)).resolve_right ?_
    rintro ⟨x,hx,e⟩
    exact (right x hx.2).ne e.symm
  have q₀ : b ∈ f '' (K ∩ B) := by
    refine (sur (right_mem_Icc.mpr ab)).resolve_left ?_
    rintro ⟨x,hx,e⟩
    exact (left x hx.2).ne e
  obtain ⟨t,_,⟨p,⟨hp,u⟩,ep⟩,⟨q,⟨hq,v⟩,eq⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      (((kk.inter_right ca).image cf).isClosed) (((kk.inter_right cb).image cf).isClosed)
      sur ⟨a,left_mem_Icc.mpr ab,p₀⟩ ⟨b,right_mem_Icc.mpr ab,q₀⟩
  refine ⟨t,⟨(right q v).trans_eq eq,ep.symm.trans_lt (left p u)⟩,
    p,hp,q,hq,ep,eq,fun e => disjoint_left.mp apart (e ▸ u) v,?_⟩
  intro C sc nc pc qc
  obtain ⟨z,_,az,bz⟩ := isPreconnected_closed_iff.mp nc A B ca cb
    (sc.trans split) ⟨p,pc,u⟩ ⟨q,qc,v⟩
  exact disjoint_left.mp apart az bz

variable {f g F G : ℝ → ℝ} {L T a m : ℝ}

/-- A compact enclosing band for the switches. -/
def innerBand (f g : ℝ → ℝ) (a T : ℝ) : Set DepthTriple :=
  {p | cutoff p ∈ Icc a T ∧ NonnegativeInner f g p}

theorem compact_inner_band (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (ap : 0 < a) (T : ℝ) :
    IsCompact (innerBand f g a T) := by
  let W : Set DepthTriple :=
    {p ∈ Icc (0,0,0) (T,T,T) | a ≤ cutoff p ∧
      f (inwardF p)+g (inwardG p) = p.2.2 ∧
      0 ≤ leftChange f p.1 p.2.1 p.2.2 ∧ 0 ≤ rightChange g p.1 p.2.1 p.2.2}
  have c : IsCompact W := by
    unfold W inwardF inwardG leftChange rightChange
    simp only [Set.setOf_and]
    apply IsCompact.inter_right isCompact_Icc
    apply IsClosed.inter (isClosed_le continuous_const cutoff_cont)
    apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  suffices innerBand f g a T = W by rwa [this]
  ext p
  constructor
  · rintro ⟨d,v⟩
    have up := max_le_iff.mp d.2
    have s := v.depth.trans_le (min_le_left _ _)
    have t := v.depth.trans_le (min_le_right _ _)
    exact ⟨⟨⟨v.pos.le.trans s.le,v.pos.le.trans t.le,v.pos.le⟩,
      up.1,up.2,s.le.trans up.1⟩,d.1,v.inner,v.left,v.right⟩
  rintro ⟨box,lo,i,l,r⟩
  have b : max p.1 p.2.1 ≤ T := max_le box.2.1 box.2.2.1
  have h : 0 < p.2.2 := by
    rcases (show 0 ≤ p.2.2 from box.1.2.2).eq_or_lt with e|e
    · unfold inwardF inwardG at i
      rw [← e,sub_zero,sub_zero] at i
      have t := chart_positive hf hg (L := T)
        (s := p.1) (t := p.2.1) ⟨⟨box.1.1,box.2.1⟩,⟨box.1.2.1,box.2.2.1⟩,by
          rcases le_max_iff.mp lo with k|k <;> linarith [show 0 ≤ p.1 from box.1.1,
            show 0 ≤ p.2.1 from box.1.2.1]⟩
      exact (t.ne' i).elim
    exact e
  exact ⟨⟨lo,b⟩,h,genuine_inner_depths hf hg h i l r,i,l,r⟩

def ExitOn (f g F G : ℝ → ℝ) (p : DepthTriple) :=
  ∃ u, ExitAt f g F G (cutoff p) p.1 p.2.1 p.2.2 u

private def triple (p : CutData) : DepthTriple := (p.1,p.2.1,p.2.2.1)

/-- The projection retains the whole unshortened placement. Compactness
uses the derivative estimate uniformly over a closed positive band. -/
theorem exit_cover (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ap : 0 < a) (at' : a ≤ T) (tl : T ≤ L) (exits : SharedExits f g F G T) :
    ∃ K ⊆ innerBand f g a T, IsCompact K ∧ Icc a T ⊆ cutoff '' K ∧
      ∀ p ∈ K, ExitOn f g F G p := by
  obtain ⟨m,mp,fl⟩ := short_floor hf hg cf cg e j ap at'
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun z => (j z).continuousAt
  let B := {p ∈ weakSet f g F G a T m | cutError f g (cutoff (triple p)) p ≤ 0}
  have ce : Continuous (fun p : CutData => cutError f g (cutoff (triple p)) p) := by
    unfold cutError cutoff triple leftChange rightChange
    fun_prop
  have kb : IsCompact B := (weak_compact cf cg cF cG a T m).inter_right
    (isClosed_le ce continuous_const)
  have ct : Continuous triple := by unfold triple; fun_prop
  have band (p) (hp : p ∈ B) : cutoff (triple p) ∈ Icc a T :=
    ⟨hp.1.2.1,max_le hp.1.1.2.1 hp.1.1.2.2.1⟩
  have val (p) (hp : p ∈ B) :
      ExitAt f g F G (cutoff (triple p)) p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    weak_exit (U := T) w hf hg mp ((band p hp).2.trans tl)
      ⟨hp.1.1,le_rfl,hp.1.2.2⟩ hp.2
  refine ⟨triple '' B,?_,kb.image ct,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨band _ hp,(val _ hp).nonnegative⟩
  · intro y hy
    obtain ⟨s,t,h,u,d⟩ := exits y ⟨ap.trans_le hy.1,hy.2⟩
    have mx : max s t ∈ Icc a T := d.cut.symm ▸ hy
    have mu := fl s t u mx d.short d.integral
    have hpos := d.short.trans_le d.bound
    obtain ⟨sh,th⟩ := lt_min_iff.mp d.depth
    obtain ⟨sl,lt⟩ := max_le_iff.mp mx.2
    have ht := sh.le.trans sl
    have le₁ : (t-s)*leftChange f s t h ≤ 0 := by
      rcases le_or_gt (t-s) 0 with n|p
      · exact mul_nonpos_of_nonpos_of_nonneg n d.left
      rw [d.rule.1 p,mul_zero]
    have le₂ : (s-t)*rightChange g s t h ≤ 0 := by
      rcases le_or_gt (s-t) 0 with n|p
      · exact mul_nonpos_of_nonpos_of_nonneg n d.right
      rw [d.rule.2 (by linarith),mul_zero]
    refine ⟨(s,t,h),⟨(s,t,h,u),?_,rfl⟩,d.cut⟩
    exact ⟨⟨⟨⟨(hpos.trans sh).le,(hpos.trans th).le,hpos.le,mu⟩,sl,lt,ht,d.bound.trans ht⟩,
      mx.1,d.bound,d.outer.le,d.inner,d.integral,d.left,d.right⟩,
      max_le (sub_nonpos.mpr le_rfl) (max_le le₁ le₂)⟩
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,val _ hp⟩

/-- At some cutoff strictly below each prescribed small upper scale,
two distinct actual exits lie in different parts of the full
nonnegative inner locus in a compact band. -/
theorem split_exits (w : CornerLift (outerVector f g) L)
    (v : CornerLift (innerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 2*T ≤ L) (exits : SharedExits f g F G T) :
    ∃ a ∈ Ioo 0 T, ∃ y ∈ Ioo a T, ∃ p q : DepthTriple,
      cutoff p = y ∧ cutoff q = y ∧ ExitOn f g F G p ∧ ExitOn f g F G q ∧ p ≠ q ∧
      ∀ C ⊆ innerBand f g a T, IsPreconnected C → p ∈ C → q ∈ C → False := by
  obtain ⟨a,ha,sep⟩ := exit_band_separation v hf hg cf cg tp tl
  obtain ⟨K,sub,k,c,d⟩ := exit_cover w hf hg cf cg e j ha.1 ha.2.le (by linarith) exits
  obtain ⟨y,hy,p,hp,q,hq,ep,eq,ne,apart⟩ := switch_level ha.2.le cutoff_cont
    (compact_inner_band hf hg cf cg ha.1 T) k sub c (by
      intro C sC kC nC
      apply sep C kC nC
      exact fun z hz => ⟨(sC hz).2,by linarith only [(sC hz).1.2,tl]⟩)
  exact ⟨a,ha,y,hy,p,q,ep,eq,d _ hp,d _ hq,ne,apart⟩

theorem ExitOn.positive {p : DepthTriple} (hp : ExitOn f g F G p) :
    CommonLevel f g (cutoff p) p ∧ 0 < outerGap f g p := by
  obtain ⟨u,d⟩ := hp
  exact ⟨d.level,sub_pos.mpr d.outer⟩

/-- Two positive and one negative placement sharing one maximum
cutoff, q = 0, and the switch and tie conditions. -/
theorem three_at_cut (w : CornerLift (outerVector f g) L)
    (v : CornerLift (innerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 2*T ≤ L) (fail : ∀ y ∈ Ioc 0 T, TopFailures f g F G y) :
    ∃ y ∈ Ioo 0 T, ∃ p q r : DepthTriple,
      CommonLevel f g y p ∧ CommonLevel f g y q ∧ CommonLevel f g y r ∧
      p ≠ q ∧ ExitOn f g F G p ∧ ExitOn f g F G q ∧
      0 < outerGap f g p ∧ 0 < outerGap f g q ∧ outerGap f g r < 0 := by
  have exits := shared_exits_of_top_failures w hf hg cf cg e j (by linarith) fail
  obtain ⟨a,ha,y,hy,p,q,ep,eq,hp,hq,ne,_⟩ :=
    split_exits w v hf hg cf cg e j tp tl exits
  have yy : y ∈ Ioo 0 T := ⟨ha.1.trans hy.1,hy.2⟩
  obtain ⟨C,_,_,all,_,r,hr,i⟩ := negative_cutoff w hf hg cf cg
    (show y ∈ Ioc 0 L from ⟨yy.1,by linarith [yy.2]⟩)
  have a₁ := hp.positive.1
  have a₂ := hq.positive.1
  rw [ep] at a₁
  rw [eq] at a₂
  exact ⟨y,yy,p,q,r,a₁,a₂,(all r hr).level i,ne,hp,hq,
    hp.positive.2,hq.positive.2,sub_neg.mpr ((all r hr).outside i)⟩

end SquarePeg.ArcReturn.PairedDepths
end
