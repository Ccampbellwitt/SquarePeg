import Mathlib
import SquarePeg.OuterArc

/-!
# Relative angular obstruction on a separating set

The parameter space T may be a continuum with no paths. A relative
obstruction on one X-slice survives on the intersection of two closed
sets separating that slice from another. A phase supported in an open
region can then be localized, keeping the prescribed boundary values.
-/

namespace SquarePeg.AngularTransfer

open Set RelativePhase

variable {X T : Type*} [MetricSpace X] [CompactSpace X]
  [MetricSpace T] [PreconnectedSpace T]

/-- The overlap contains the fixed locus. This is harmless in applications
since one can adjoin that locus to both sides of a closed cover. -/
theorem transfer_on_overlap {E D : Set (T × X)} {Z : Set X}
    {H : T × X → Circle} {a b : T}
    (hE : IsClosed E) (hD : IsClosed D) (hcov : ∀ p, p ∈ E ∨ p ∈ D)
    (ha : ∀ x, (a,x) ∈ E) (hb : ∀ x, (b,x) ∈ D)
    (hc : Continuous H) (hz : ∀ t, ∀ z ∈ Z, (t,z) ∈ E ∩ D ∧ H (t,z) = 1)
    (he : Essential Z (fun x => H (a,x))) :
    Essential {p : ↥(E ∩ D) | p.val.2 ∈ Z} (fun p => H p.val) := by
  classical
  rintro ⟨l,hl,el,zl⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq (hE.inter hD)
    (⟨l,hl⟩ : C(↥(E ∩ D), ℝ))
  have eq (p : T × X) (hp : p ∈ E ∩ D) : g p = l ⟨p,hp⟩ :=
    DFunLike.congr_fun hg ⟨p,hp⟩
  have agree (p : T × X) (hp : p ∈ E ∩ D) : H p = Circle.exp (g p) := by
    rw [eq p hp]
    exact (el ⟨p,hp⟩).symm
  let P := E.piecewise H (fun p => Circle.exp (g p))
  have hp : Continuous P := by
    apply continuous_piecewise
    · intro p h
      rw [frontier_eq_closure_inter_closure,hE.closure_eq] at h
      have hs : Eᶜ ⊆ D := fun q hq => (hcov q).resolve_left hq
      exact agree p ⟨h.1,closure_minimal hs hD h.2⟩
    · exact hc.continuousOn
    · exact (Circle.exp.continuous.comp g.continuous).continuousOn
  have left (p : T × X) (h : p ∈ E) : P p = H p := by
    simp only [P,Set.piecewise,if_pos h]
  have right (x : X) : P (b,x) = Circle.exp (g (b,x)) := by
    by_cases h : (b,x) ∈ E
    · exact (left _ h).trans (agree _ ⟨h,hb x⟩)
    · simp only [P,Set.piecewise,if_neg h]
  have rel (t : T) (z : X) (h : z ∈ Z) : P (t,z) = H (a,z) :=
    (left _ (hz t z h).1.1).trans ((hz t z h).2.trans (hz a z h).2.symm)
  have bad : Essential Z (fun x => Circle.exp (g (b,x))) :=
    essential_homotopy he P hp a b (fun x => left _ (ha x)) right rel
  refine bad ⟨fun x => g (b,x), g.continuous.comp (continuous_const.prodMk continuous_id),
    fun _ => rfl, ?_⟩
  intro z h
  exact (eq _ (hz b z h).1).trans (zl ⟨(b,z),(hz b z h).1⟩ h)

omit [CompactSpace X] in
/-- Keep all integer boundary corrections. The support can be restricted
to any closed set P containing U, with zero normalization on P outside U. -/
theorem localize_support {Z P U : Set X} {F : X → Circle}
    (he : Essential Z F) (hp : IsClosed P) (hu : IsOpen U)
    (hs : U ⊆ P) (hd : Disjoint Z U) (hoff : ∀ p ∉ U, F p = 1) :
    Essential {p : P | p.val ∉ U} (fun p => F p.val) := by
  classical
  rintro ⟨l,hl,el,zl⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hp (⟨l,hl⟩ : C(↥P, ℝ))
  have eq (p : X) (h : p ∈ P) : g p = l ⟨p,h⟩ := DFunLike.congr_fun hg ⟨p,h⟩
  let f := U.piecewise (fun p => g p) (fun _ => (0 : ℝ))
  have hf : Continuous f := by
    apply continuous_piecewise
    · intro p h
      rw [frontier_eq_closure_inter_closure,hu.isClosed_compl.closure_eq] at h
      have hP := closure_minimal hs hp h.1
      exact (eq p hP).trans (zl ⟨p,hP⟩ h.2)
    · exact g.continuous.continuousOn
    · exact continuous_const.continuousOn
  refine he ⟨f,hf,?_,?_⟩
  · intro p
    by_cases h : p ∈ U
    · simp only [f,Set.piecewise,if_pos h,eq p (hs h)]
      exact el ⟨p,hs h⟩
    · simp only [f,Set.piecewise,if_neg h,Circle.exp_zero,hoff p h]
  · intro z h
    simp only [f,Set.piecewise,if_neg (Set.disjoint_left.mp hd h)]

/-- One compact connected subset of the localized overlap reaches both
boundary rays and all intermediate directions. The supplied functions
are the angular coordinates on the closed support. -/
theorem supported_rays {Z P U : Set X} {F : X → Circle}
    (he : Essential Z F) (hp : IsClosed P) (hu : IsOpen U)
    (hs : U ⊆ P) (hd : Disjoint Z U) (hoff : ∀ p ∉ U, F p = 1)
    {x y : ↥P → ℝ} (hx : Continuous x) (hy : Continuous y)
    (up : ∀ p, 0 ≤ y p) (miss : ∀ p, y p = 0 → x p ≠ 0)
    (edge : ∀ p : P, p.val ∉ U → y p = 0)
    (phase : ∀ p : P, F p.val = Circle.exp (OuterArc.angle (x p) (y p))) :
    ∃ C : Set ↥P, IsCompact C ∧ IsConnected C ∧
      (∃ a ∈ C, y a = 0 ∧ x a < 0) ∧ (∃ b ∈ C, y b = 0 ∧ 0 < x b) ∧
      ∀ r : ℝ, ∃ p ∈ C, 0 < y p ∧ x p = r * y p := by
  letI : CompactSpace ↥P := isCompact_iff_compactSpace.mp hp.isCompact
  apply OuterArc.outward_rays hx hy up miss
  have h := localize_support he hp hu hs hd hoff
  rintro ⟨l,hl,el,zl⟩
  exact h ⟨l,hl,fun p => (el p).trans (phase p).symm,fun p hp' => zl p (edge p hp')⟩

/-- For a compact test set P, either one component joins the two
prescribed end sets or a continuous real function on the ambient space
separates the ends and takes only the values zero and one on P.
In the chord application P includes both end circles. -/
theorem spanning_or_switch {P L R : Set X}
    (hp : IsClosed P) (hl : IsClosed L) (hr : IsClosed R)
    (hlp : L ⊆ P) (hrp : R ⊆ P) :
    (∃ a b : ↥P, b ∈ connectedComponent a ∧ a.val ∈ L ∧ b.val ∈ R) ∨
    ∃ w : X → ℝ, Continuous w ∧ (∀ x ∈ L, w x = 0) ∧
      (∀ x ∈ R, w x = 1) ∧ ∀ x ∈ P, w x = 0 ∨ w x = 1 := by
  classical
  letI : CompactSpace ↥P := isCompact_iff_compactSpace.mp hp.isCompact
  let A : Set ↥P := {x | x.val ∈ L}
  let B : Set ↥P := {x | x.val ∈ R}
  have ha : IsClosed A := hl.preimage continuous_subtype_val
  have hb : IsClosed B := hr.preimage continuous_subtype_val
  by_cases h : ∀ a ∈ A, Disjoint (connectedComponent a) B
  · right
    obtain ⟨V,hv,hi,hd⟩ := (OuterArc.clopen_separation_iff ha hb).mpr h
    let f := V.piecewise (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    have hf : Continuous f := Continuous.piecewise (by simp [hv.frontier_eq])
      continuous_const continuous_const
    obtain ⟨w,hw⟩ := ContinuousMap.exists_restrict_eq hp (⟨f,hf⟩ : C(↥P, ℝ))
    have eq (x : X) (hx : x ∈ P) : w x = f ⟨x,hx⟩ :=
      DFunLike.congr_fun hw ⟨x,hx⟩
    refine ⟨w,w.continuous,?_,?_,?_⟩
    · intro x hx
      have hvx : (⟨x,hlp hx⟩ : P) ∈ V := hi (show (⟨x,hlp hx⟩ : P) ∈ A from hx)
      rw [eq x (hlp hx)]
      simp only [f,Set.piecewise,if_pos hvx]
    · intro x hx
      have hvx : (⟨x,hrp hx⟩ : P) ∉ V := fun h' => Set.disjoint_left.mp hd h' hx
      rw [eq x (hrp hx)]
      simp only [f,Set.piecewise,if_neg hvx]
    · intro x hx
      rw [eq x hx]
      by_cases hvx : (⟨x,hx⟩ : P) ∈ V <;> simp [f,Set.piecewise,hvx]
  · left
    by_contra hn
    apply h
    intro a ha'
    exact Set.disjoint_left.mpr (fun b hba hb' => hn ⟨a,b,hba,ha',hb'⟩)

/-- Transfer on a scalar level, retaining the fixed rows in the domain.
Only inequalities on the first and last slices are required. -/
theorem transfer_on_level {Z : Set X} {H : T × X → Circle}
    {w : T × X → ℝ} {a b : T} {c : ℝ}
    (hz : IsClosed Z) (hw : Continuous w) (hc : Continuous H)
    (ha : ∀ x, w (a,x) ≤ c) (hb : ∀ x, c ≤ w (b,x))
    (hfix : ∀ t, ∀ z ∈ Z, H (t,z) = 1)
    (he : Essential Z (fun x => H (a,x))) :
    Essential {p : ↥({p | w p = c} ∪ (univ ×ˢ Z)) | p.val.2 ∈ Z}
      (fun p => H p.val) := by
  let E := {p | w p ≤ c} ∪ (univ ×ˢ Z)
  let D := {p | c ≤ w p} ∪ (univ ×ˢ Z)
  have hE : IsClosed E := (isClosed_le hw continuous_const).union (isClosed_univ.prod hz)
  have hD : IsClosed D := (isClosed_le continuous_const hw).union (isClosed_univ.prod hz)
  have eq : {p | w p = c} ∪ (univ ×ˢ Z) = E ∩ D := by
    ext p
    change w p = c ∨ p ∈ univ ×ˢ Z ↔
      (w p ≤ c ∨ p ∈ univ ×ˢ Z) ∧ (c ≤ w p ∨ p ∈ univ ×ˢ Z)
    constructor
    · rintro (h|h)
      · exact ⟨Or.inl h.le, Or.inl h.ge⟩
      · exact ⟨Or.inr h, Or.inr h⟩
    · rintro ⟨h₁,h₂⟩
      by_cases h : p ∈ univ ×ˢ Z
      · exact Or.inr h
      · exact Or.inl (le_antisymm (h₁.resolve_right h) (h₂.resolve_right h))
  rw [eq]
  refine transfer_on_overlap hE hD ?_ (fun x => Or.inl (ha x))
    (fun x => Or.inl (hb x)) hc ?_ he
  · intro p
    exact (le_total (w p) c).imp Or.inl Or.inl
  · intro t z h
    exact ⟨⟨Or.inr ⟨mem_univ _,h⟩,Or.inr ⟨mem_univ _,h⟩⟩,hfix t z h⟩

/-- The level itself inherits the relative obstruction, after deleting
the auxiliary fixed rows away from the level. -/
theorem on_level [CompactSpace T] {Z : Set X} {H : T × X → Circle}
    {w : T × X → ℝ} {a b : T} {c : ℝ}
    (hz : IsClosed Z) (hw : Continuous w) (hc : Continuous H)
    (ha : ∀ x, w (a,x) ≤ c) (hb : ∀ x, c ≤ w (b,x))
    (hfix : ∀ t, ∀ z ∈ Z, H (t,z) = 1)
    (he : Essential Z (fun x => H (a,x))) :
    Essential {p : ↥{p | w p = c} | p.val.2 ∈ Z} (fun p => H p.val) := by
  let L := {p | w p = c}
  let J := L ∪ (univ ×ˢ Z)
  have hL : IsClosed L := isClosed_eq hw continuous_const
  have hJ : IsClosed J := hL.union (isClosed_univ.prod hz)
  letI : CompactSpace ↥J := isCompact_iff_compactSpace.mp hJ.isCompact
  let P : Set ↥J := {p | p.val ∈ L}
  let U : Set ↥J := {p | p.val.2 ∉ Z}
  have hp : IsClosed P := hL.preimage continuous_subtype_val
  have hu : IsOpen U := hz.isOpen_compl.preimage (continuous_snd.comp continuous_subtype_val)
  have hs : U ⊆ P := fun p h => p.property.resolve_right (fun h' => h h'.2)
  have hd : Disjoint {p : ↥J | p.val.2 ∈ Z} U :=
    disjoint_left.mpr (fun _ h h' => h' h)
  have hoff (p : ↥J) (h : p ∉ U) : H p.val = 1 :=
    hfix _ _ (not_not.mp h)
  have h := localize_support (transfer_on_level hz hw hc ha hb hfix he) hp hu hs hd hoff
  let f : ↥P → ↥L := fun p => ⟨p.val.val,p.property⟩
  have hval : Continuous (fun p : ↥P => p.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have hf : Continuous f := hval.subtype_mk _
  rintro ⟨l,hl,el,zl⟩
  exact h ⟨fun p => l (f p),hl.comp hf,fun p => el (f p),
    fun p h' => zl (f p) (not_not.mp h')⟩

/-- A scalar level separating two vertical fibers in a product with an
interval contains a continuum joining the two horizontal faces. -/
theorem level_crossing [CompactSpace T] {w : T × unitInterval → ℝ}
    {a b : T} {c : ℝ} (hw : Continuous w)
    (ha : ∀ x, w (a,x) ≤ c) (hb : ∀ x, c ≤ w (b,x)) :
    ∃ C : Set (T × unitInterval), IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, w p = c) ∧ (∃ p ∈ C, p.2 = 0) ∧ (∃ q ∈ C, q.2 = 1) := by
  let Z : Set unitInterval := {0} ∪ {1}
  have hz : IsClosed Z := isClosed_singleton.union isClosed_singleton
  let f : unitInterval → ℝ := fun x => 2 * Real.pi * x.val
  have hf : Continuous f := continuous_const.mul continuous_subtype_val
  let H := fun p : T × unitInterval => Circle.exp (f p.2)
  have hc : Continuous H := Circle.exp.continuous.comp (hf.comp continuous_snd)
  have h0 : f 0 = 0 := mul_zero _
  have h1 : f 1 = 2 * Real.pi := mul_one _
  have fix (t : T) (z : unitInterval) (h : z ∈ Z) : H (t,z) = 1 := by
    rcases h with h|h
    · have : z = 0 := h
      simp [H,this,h0]
    · have : z = 1 := h
      simp [H,this,h1,Circle.exp_two_pi]
  have he : Essential Z (fun x => H (a,x)) := by
    rintro ⟨l,hl,el,zl⟩
    have hlow : f 0 - l 0 = 0 := by rw [h0,zl 0 (Or.inl rfl),sub_zero]
    have hhigh : f 1 - l 1 = 2 * Real.pi := by rw [h1,zl 1 (Or.inr rfl),sub_zero]
    obtain ⟨p,_,hp⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (0 : unitInterval)) (mem_univ 1) (hf.sub hl).continuousOn
      (show Real.pi ∈ Icc (f 0 - l 0) (f 1 - l 1) by
        rw [hlow,hhigh]; constructor <;> linarith [Real.pi_pos])
    apply Circle.exp_pi_ne_one
    rw [← hp,Circle.exp_sub,el]
    exact div_self' _
  have bad := on_level hz hw hc ha hb fix he
  let P := {p | w p = c}
  let L := P ∩ {p : T × unitInterval | p.2 = 0}
  let R := P ∩ {p : T × unitInterval | p.2 = 1}
  have hp : IsClosed P := isClosed_eq hw continuous_const
  have hl : IsClosed L := hp.inter (isClosed_eq continuous_snd continuous_const)
  have hr : IsClosed R := hp.inter (isClosed_eq continuous_snd continuous_const)
  rcases spanning_or_switch hp hl hr inter_subset_left inter_subset_left with h|h
  · obtain ⟨p,q,hq,hp0,hq1⟩ := h
    letI : CompactSpace ↥P := isCompact_iff_compactSpace.mp hp.isCompact
    refine ⟨Subtype.val '' connectedComponent p,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,
      ⟨p.val,⟨p,mem_connectedComponent,rfl⟩,hp0.2⟩,⟨q.val,⟨q,hq,rfl⟩,hq1.2⟩⟩
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  · obtain ⟨g,hg,gl,gr,gb⟩ := h
    exfalso
    refine bad ⟨fun p => f p.val.2 - 2 * Real.pi * g p.val,
      (hf.comp (continuous_snd.comp continuous_subtype_val)).sub
        (continuous_const.mul (hg.comp continuous_subtype_val)),?_,?_⟩
    · intro p
      rcases gb _ p.property with h|h <;>
        simp [H,Circle.exp_sub,h,Circle.exp_two_pi]
    · intro p h
      change f p.val.2 - 2 * Real.pi * g p.val = 0
      rcases h with h|h
      · have e : p.val.2 = 0 := h
        rw [gl _ ⟨p.property,e⟩,e,h0,mul_zero,sub_zero]
      · have e : p.val.2 = 1 := h
        rw [gr _ ⟨p.property,e⟩,e,h1,mul_one,sub_self]

/-- Either the test set spans the ends, or a single compact connected
family crosses the whole interval away from simultaneous test membership.
The same switch is evaluated at both projections. -/
theorem paired_crossing [CompactSpace T] {P L R : Set X}
    (hp : IsClosed P) (hl : IsClosed L) (hr : IsClosed R)
    (hlp : L ⊆ P) (hrp : R ⊆ P)
    {f g : T × unitInterval → X} (hf : Continuous f) (hg : Continuous g)
    {a b : T} (ha : ∀ x, f (a,x) = g (a,x))
    (hb : ∀ x, f (b,x) ∈ R ∧ g (b,x) ∈ L) :
    (∃ p q : ↥P, q ∈ connectedComponent p ∧ p.val ∈ L ∧ q.val ∈ R) ∨
    ∃ C : Set (T × unitInterval), IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, ¬ (f p ∈ P ∧ g p ∈ P)) ∧
      (∃ p ∈ C, p.2 = 0) ∧ (∃ q ∈ C, q.2 = 1) := by
  rcases spanning_or_switch hp hl hr hlp hrp with h|⟨w,hw,h0,h1,hp'⟩
  · exact Or.inl h
  right
  let d := fun p => w (f p) - w (g p)
  have hd : Continuous d := (hw.comp hf).sub (hw.comp hg)
  have hlo (x : unitInterval) : d (a,x) ≤ 1/2 := by
    unfold d
    rw [ha x]
    linarith
  have hhi (x : unitInterval) : 1/2 ≤ d (b,x) := by
    unfold d
    rw [h1 _ (hb x).1,h0 _ (hb x).2]
    norm_num
  obtain ⟨C,hc,hcon,hval,hleft,hright⟩ := level_crossing hd hlo hhi
  refine ⟨C,hc,hcon,?_,hleft,hright⟩
  rintro p h ⟨hfp,hgp⟩
  have eq : w (f p) - w (g p) = 1/2 := hval p h
  rcases hp' _ hfp with h₁|h₁ <;> rcases hp' _ hgp with h₂|h₂ <;> linarith

/-- A continuous label that is binary below and at d, with both values
attained there, switches on one component of the closed superlevel.
The two witnesses have exactly the same height d. -/
theorem matched_level [CompactSpace T] {L f : T → ℝ} {d : ℝ}
    (hL : Continuous L) (hf : Continuous f)
    (hbin : ∀ t, L t ≤ d → f t = 0 ∨ f t = 1)
    {a b : T} (ha : L a ≤ d) (hb : L b ≤ d) (h0 : f a = 0) (h1 : f b = 1) :
    ∃ p q : ↥{t | d ≤ L t}, q ∈ connectedComponent p ∧
      L p.val = d ∧ f p.val = 0 ∧ L q.val = d ∧ f q.val = 1 := by
  classical
  let P := {t | d ≤ L t}
  let A := {t | L t = d} ∩ {t | f t = 0}
  let B := {t | L t = d} ∩ {t | f t = 1}
  have hp : IsClosed P := isClosed_le continuous_const hL
  have hA : IsClosed A := (isClosed_eq hL continuous_const).inter
    (isClosed_eq hf continuous_const)
  have hB : IsClosed B := (isClosed_eq hL continuous_const).inter
    (isClosed_eq hf continuous_const)
  have hAP : A ⊆ P := fun _ h => le_of_eq (Eq.symm h.1)
  have hBP : B ⊆ P := fun _ h => le_of_eq (Eq.symm h.1)
  rcases spanning_or_switch hp hA hB hAP hBP with h|⟨g,hg,ga,gb,gg⟩
  · obtain ⟨p,q,hq,u,v⟩ := h
    exact ⟨p,q,hq,u.1,u.2,v.1,v.2⟩
  have agree (t : T) (ht : L t = d) : g t = f t := by
    rcases hbin t ht.le with z|z
    · exact (ga t ⟨ht,z⟩).trans z.symm
    · exact (gb t ⟨ht,z⟩).trans z.symm
  let F := P.piecewise g f
  have hc : Continuous F := by
    apply continuous_piecewise
    · intro t ht
      rw [frontier_eq_closure_inter_closure,hp.closure_eq] at ht
      have sub : Pᶜ ⊆ {t | L t ≤ d} :=
        fun x hx => (lt_of_not_ge (show ¬ d ≤ L x from hx)).le
      have le : L t ≤ d := closure_minimal sub (isClosed_le hL continuous_const) ht.2
      exact agree t (le_antisymm le ht.1)
    · exact hg.continuousOn
    · exact hf.continuousOn
  have low (t : T) (ht : L t ≤ d) : F t = f t := by
    by_cases h : t ∈ P
    · simp only [F,Set.piecewise,if_pos h]
      exact agree t (le_antisymm ht h)
    · simp only [F,Set.piecewise,if_neg h]
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
    (mem_univ a) (mem_univ b) hc.continuousOn
    (show (1/2 : ℝ) ∈ Icc (F a) (F b) by
      rw [low a ha,low b hb,h0,h1]
      constructor <;> norm_num)
  have bin : F t = 0 ∨ F t = 1 := by
    by_cases h : t ∈ P
    · simp only [F,Set.piecewise,if_pos h]
      exact gg t h
    · have lt : L t < d := lt_of_not_ge (show ¬ d ≤ L t from h)
      rw [low t lt.le]
      exact hbin t lt.le
  exfalso
  rcases bin with z|z <;> linarith

end SquarePeg.AngularTransfer
