import SquarePeg.CrossingMask

/-! # Joining crossings on compact strips into one open-interval crossing

A point belongs to a good component of a strip if the component reaches
both end faces. This condition is closed on the strip. Trimming a compact
crossing from the outside in produces points satisfying every finite list
of conditions simultaneously. Compactness of the innermost strip then
provides a single point whose component in the full locus meets every level.
-/

namespace SquarePeg.GapOpenCrossing
open Set

variable {X : Type*} [MetricSpace X] {Z : Set (ℝ × X)}

def strip (Z : Set (ℝ × X)) (a b : ℝ) := {p ∈ Z | p.1 ∈ Icc a b}

private def reaches (Z : Set (ℝ × X)) (r : ℝ) :=
  {p : Z | ∃ q ∈ connectedComponent p, q.val.1 = r}

private theorem closed_reaches (hz : IsCompact Z) (r : ℝ) :
    IsClosed (reaches Z r) := by
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz
  let R : Set Z := {q | q.val.1 = r}
  have hr : IsClosed R := isClosed_eq continuous_subtype_val.fst continuous_const
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨V,hV,hpV,hd⟩ :=
    (OuterArc.clopen_separation_iff (isClosed_singleton (x := p)) hr).mpr (by
      rintro x hx
      obtain rfl : x = p := hx
      exact disjoint_left.mpr fun y hy h => hp ⟨y,hy,h⟩)
  refine ⟨V,?_,hV.isOpen,hpV (mem_singleton p)⟩
  rintro x hx ⟨y,hy,hr'⟩
  exact disjoint_left.mp hd (hV.connectedComponent_subset hx hy) hr'

private def good (Z : Set (ℝ × X)) (a b : ℝ) : Set (ℝ × X) :=
  Subtype.val '' (reaches Z a ∩ reaches Z b)

private theorem compact_good (hz : IsCompact Z) (a b : ℝ) :
    IsCompact (good Z a b) := by
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz
  exact ((closed_reaches hz a).inter (closed_reaches hz b)).isCompact.image
    continuous_subtype_val

private def spans (C : Set (ℝ × X)) (a b : ℝ) :=
  ∀ r ∈ Icc a b, ∃ x, (r,x) ∈ C

private theorem good_of_spans {C : Set (ℝ × X)} {a b : ℝ}
    (hsub : C ⊆ Z) (hk : IsConnected C) (hab : a ≤ b) (h : spans C a b) :
    C ⊆ good Z a b := by
  intro p hp
  have reach (r : ℝ) (hr : r ∈ Icc a b) : (⟨p,hsub hp⟩ : Z) ∈ reaches Z r := by
    obtain ⟨x,hx⟩ := h r hr
    have hy := hk.isPreconnected.subset_connectedComponentIn hp hsub hx
    rw [connectedComponentIn_eq_image (hsub hp)] at hy
    obtain ⟨y,hy,e⟩ := hy
    exact ⟨y,hy,by rw [e]⟩
  exact ⟨⟨p,hsub hp⟩,⟨reach a ⟨le_rfl,hab⟩,reach b ⟨hab,le_rfl⟩⟩,rfl⟩

/-- Trim a continuum crossing to a closed subinterval. The part left
inside the subinterval may be disconnected, so a component is selected. -/
private theorem trim {C : Set (ℝ × X)} {a b : ℝ} (hc : IsCompact C)
    (hk : IsConnected C) (hab : a < b) (h : spans C a b) :
    ∃ K ⊆ strip C a b, IsCompact K ∧ IsConnected K ∧ spans K a b := by
  let T := strip C a b
  have ct : IsCompact T := hc.inter_right (isClosed_Icc.preimage continuous_fst)
  letI : CompactSpace T := isCompact_iff_compactSpace.mp ct
  let L : Set T := {x | x.val.1 = a}
  let R : Set T := {x | x.val.1 = b}
  have hL : IsClosed L := isClosed_eq continuous_subtype_val.fst continuous_const
  have hR : IsClosed R := isClosed_eq continuous_subtype_val.fst continuous_const
  by_contra bad
  obtain ⟨V,hV,hl,hr⟩ := (OuterArc.clopen_separation_iff hL hR).mpr (by
    intro x hx
    refine disjoint_left.mpr ?_
    intro y hy hyR
    apply bad
    refine ⟨Subtype.val '' connectedComponent x,?_,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_⟩
    · rintro _ ⟨z,_,rfl⟩
      exact z.property
    · intro r hr
      have hxy : r ∈ Icc x.val.1 y.val.1 := by
        rw [show x.val.1 = a from hx, show y.val.1 = b from hyR]
        exact hr
      obtain ⟨z,hz,e⟩ := isConnected_connectedComponent.isPreconnected.intermediate_value
        (mem_connectedComponent (x := x)) hy continuous_subtype_val.fst.continuousOn hxy
      refine ⟨z.val.2,z,hz,?_⟩
      change z.val.1 = r at e
      rw [← e])
  let U : Set (ℝ × X) := {p | p.1 ≤ a} ∪ Subtype.val '' V
  let W : Set (ℝ × X) := {p | b ≤ p.1} ∪ Subtype.val '' Vᶜ
  have cu : IsClosed U := (isClosed_le continuous_fst continuous_const).union
    (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cw : IsClosed W := (isClosed_le continuous_const continuous_fst).union
    (hV.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cov : C ⊆ U ∪ W := by
    intro p hp
    by_cases ha : p.1 ≤ a
    · exact Or.inl (Or.inl ha)
    by_cases hb : b ≤ p.1
    · exact Or.inr (Or.inl hb)
    let z : T := ⟨p,hp,le_of_not_ge ha,le_of_not_ge hb⟩
    by_cases hv : z ∈ V
    · exact Or.inl (Or.inr ⟨z,hv,rfl⟩)
    · exact Or.inr (Or.inr ⟨z,hv,rfl⟩)
  obtain ⟨x,hx⟩ := h a ⟨le_rfl,hab.le⟩
  obtain ⟨y,hy⟩ := h b ⟨hab.le,le_rfl⟩
  obtain ⟨p,_,hu,hw⟩ := isPreconnected_closed_iff.mp hk.isPreconnected U W cu cw cov
    ⟨(a,x),hx,Or.inl (le_refl a)⟩ ⟨(b,y),hy,Or.inl (le_refl b)⟩
  rcases hu with ha | ⟨z,hz,rfl⟩
  · change p.1 ≤ a at ha
    rcases hw with hb | ⟨z,hz,rfl⟩
    · exact (not_le.mpr hab) (le_trans hb ha)
    · exact hz (hl (le_antisymm ha z.property.2.1))
  · rcases hw with hb | ⟨w,hw,e⟩
    · exact disjoint_left.mp hr hz (le_antisymm z.property.2.2 hb)
    · exact hw ((Subtype.ext e : w = z).symm ▸ hz)

private noncomputable def edge (n : ℕ) : ℝ := 1 / ((n : ℝ) + 3)

private theorem edge_pos (n : ℕ) : 0 < edge n := by
  unfold edge
  positivity

private theorem edge_lt (n : ℕ) : edge n < 1 - edge n := by
  have h : edge n < 1/2 := by
    unfold edge
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

private theorem edge_succ (n : ℕ) : edge (n+1) ≤ edge n := by
  unfold edge
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

private def band (Z : Set (ℝ × X)) (n : ℕ) := strip Z (edge n) (1 - edge n)

private def candidates (Z : Set (ℝ × X)) (n : ℕ) :=
  good (band Z n) (edge n) (1 - edge n)

/-- Successive trimming keeps earlier witnesses in the outer components. -/
private theorem simultaneous (Z : Set (ℝ × X)) (n : ℕ) {C : Set (ℝ × X)}
    (hsub : C ⊆ band Z n) (hc : IsCompact C) (hk : IsConnected C)
    (hs : spans C (edge n) (1 - edge n)) :
    ∃ p ∈ C, ∀ j ≤ n, p ∈ candidates Z j := by
  induction n generalizing C with
  | zero =>
    obtain ⟨p,hp⟩ := hk.nonempty
    refine ⟨p,hp,?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact good_of_spans hsub hk (edge_lt 0).le hs hp
  | succ n ih =>
    have h := edge_succ n
    obtain ⟨K,hK,cK,kK,sK⟩ := trim hc hk (edge_lt n)
      (fun r hr => hs r ⟨h.trans hr.1, hr.2.trans (sub_le_sub_left h 1)⟩)
    have subK : K ⊆ band Z n := fun _ hp => ⟨(hsub (hK hp).1).1,(hK hp).2⟩
    obtain ⟨p,hp,hj⟩ := ih subK cK kK sK
    have hpC := (hK hp).1
    refine ⟨p,hpC,?_⟩
    intro j hle
    rcases Nat.eq_or_lt_of_le hle with he | hl
    · subst j
      exact good_of_spans hsub hk (edge_lt _).le hs hpC
    · exact hj j (Nat.le_of_lt_succ hl)

/-- One component in the full locus meets every interior level. No
compactness or limiting point over the two ends of the open interval
is required. -/
theorem global_crossing
    (compact : ∀ a b : ℝ, 0 < a → a < b → b < 1 → IsCompact (strip Z a b))
    (cross : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ S ⊆ strip Z a b, IsCompact S ∧ IsConnected S ∧ ∀ r ∈ Icc a b, ∃ x, (r,x) ∈ S) :
    ∃ S ⊆ Z, IsConnected S ∧ ∀ r ∈ Ioo (0:ℝ) 1, ∃ x, (r,x) ∈ S := by
  have cc (n : ℕ) : IsCompact (candidates Z n) :=
    compact_good (compact _ _ (edge_pos n) (edge_lt n) (sub_lt_self _ (edge_pos n))) _ _
  let F := fun n : ℕ => ⋂ j ≤ n, candidates Z j
  have fc (n : ℕ) : IsClosed (F n) := isClosed_iInter fun j =>
    isClosed_iInter fun _ => (cc j).isClosed
  have fn (n : ℕ) : (F n).Nonempty := by
    obtain ⟨C,hC,cC,kC,sC⟩ := cross _ _ (edge_pos n) (edge_lt n) (sub_lt_self _ (edge_pos n))
    obtain ⟨p,_,hp⟩ := simultaneous Z n hC cC kC sC
    exact ⟨p,mem_iInter₂.mpr hp⟩
  have fd (n : ℕ) : F (n+1) ⊆ F n := fun _ hp =>
    mem_iInter₂.mpr fun j hj => mem_iInter₂.mp hp j (Nat.le_succ_of_le hj)
  have cf0 : IsCompact (F 0) :=
    (cc 0).of_isClosed_subset (fc 0) (fun _ hp => mem_iInter₂.mp hp 0 le_rfl)
  obtain ⟨p,hp⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F fd fn cf0 fc
  have cp (n : ℕ) : p ∈ candidates Z n :=
    mem_iInter₂.mp (mem_iInter.mp hp n) n le_rfl
  have pZ : p ∈ Z := by
    obtain ⟨z,_,he⟩ := cp 0
    exact he ▸ z.property.1
  refine ⟨connectedComponentIn Z p,connectedComponentIn_subset _ _,
    isConnected_connectedComponentIn_iff.mpr pZ,?_⟩
  intro r hr
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < min r (1-r) from
    lt_min hr.1 (sub_pos.mpr hr.2))
  have he : edge n < min r (1-r) := by
    apply lt_of_le_of_lt _ hn
    unfold edge
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  obtain ⟨z,⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩,ez⟩ := cp n
  have hxy : r ∈ Icc x.val.1 y.val.1 := by
    rw [ex,ey]
    constructor <;> linarith [(lt_min_iff.mp he).1,(lt_min_iff.mp he).2]
  obtain ⟨w,hw,ew⟩ := isConnected_connectedComponent.isPreconnected.intermediate_value
    hx hy continuous_subtype_val.fst.continuousOn hxy
  have hs : Subtype.val '' connectedComponent z ⊆ connectedComponentIn Z p := by
    apply (isConnected_connectedComponent.isPreconnected.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
    · exact ⟨z,mem_connectedComponent,ez⟩
    · rintro _ ⟨t,_,rfl⟩
      exact t.property.1
  change w.val.1 = r at ew
  refine ⟨w.val.2,hs ⟨w,hw,?_⟩⟩
  rw [← ew]

end SquarePeg.GapOpenCrossing
