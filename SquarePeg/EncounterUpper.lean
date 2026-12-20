import SquarePeg.EncounterSecond

/-! A clopen passage through strictly interlaced upper encounters. -/
noncomputable section
namespace SquarePeg.Encounter.Frame
open Set
open scoped unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} (F : Frame Γ K)
  {H : Set (ℝ × ℝ)}

def upper (H : Set (ℝ × ℝ)) : Set (↥F.live × I) :=
  {p | F.proj (inc F.live p) ∈ H ∧
    ∃ v, F.Rotated p (F.s p v) ∧ F.c p.1 ≤ F.s p v}

def lower (H : Set (ℝ × ℝ)) : Set (↥F.live × I) :=
  {p | F.proj (inc F.live p) ∈ H ∧
    ∃ v, F.Rotated p (F.s p v) ∧ F.s p v ≤ F.c p.1}

theorem pair_closed (d : Second Γ H) :
    IsClosed {p | F.proj (inc F.live p) ∈ H} := by
  have e : {p | F.proj (inc F.live p) ∈ H} = (F.proj ∘ inc F.live) ⁻¹' closure H :=
    Set.ext fun p => ⟨fun h => subset_closure h,fun h => d.closed ⟨h,F.in_strip p⟩⟩
  rw [e]
  exact isClosed_closure.preimage (F.cproj.comp (embedding F.live).continuous)

theorem rot_closed :
    IsClosed {z : (↥F.live × I) × I | F.Rotated z.1 (F.s z.1 z.2)} := by
  have l : Continuous (fun z : (↥F.live × I) × I => Γ (F.d z.1.1)) :=
    F.cg.comp (F.cd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
  exact isClosed_eq ((F.cg.comp F.cs).sub l)
    (continuous_const.mul ((F.cg.comp (F.cmark.comp continuous_fst)).sub l))

private theorem compact_mark {X : Type*} [TopologicalSpace X] {P : X → I → Prop}
    (h : IsClosed {z : X × I | P z.1 z.2}) : IsClosed {x | ∃ v, P x v} := by
  have eq : {x | ∃ v, P x v} = Prod.fst '' {z : X × I | P z.1 z.2} := by
    ext x
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨⟨x,v⟩,hv,rfl⟩
    · rintro ⟨⟨a,v⟩,hv,rfl⟩
      exact ⟨v,hv⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ h

theorem order_closed (d : Second Γ H) : IsClosed (F.upper H) ∧ IsClosed (F.lower H) := by
  have l : Continuous (fun z : (↥F.live × I) × I => F.c z.1.1) :=
    F.cc.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  exact ⟨(F.pair_closed d).inter (compact_mark
    (F.rot_closed.inter (isClosed_le l F.cs))), (F.pair_closed d).inter
    (compact_mark (F.rot_closed.inter (isClosed_le F.cs l)))⟩

theorem both_start {p : ↥F.live × I} (m : p ∈ F.upper H ∩ F.lower H) : p.2 = 0 := by
  obtain ⟨⟨_,u,hu,iu⟩,_,v,hv,iv⟩ := m
  have eq := F.unique (F.after p u) (F.after p v) hu hv
  have k := le_antisymm (eq.le.trans iv) iu
  rw [k] at hu
  exact F.at_start hu

theorem before_end (d : Second Γ H) (x : F.live) : (x,1) ∉ F.lower H := by
  rintro ⟨m,v,hv,iv⟩
  obtain ⟨s,hs,rot⟩ := d.genuine (F.d x) (F.mark (x,1)) m
  have k := F.unique (F.after _ v) (Ioo_subset_Icc_self hs) hv rot
  have e : F.mark (x,1) = F.c x := F.finish x
  rw [k] at iv
  exact not_le.mpr (e ▸ hs.1) iv

theorem retain {p : ↥F.live × I} (m : p ∈ F.upper H) : 0 < F.cut (inc F.live p) := by
  obtain ⟨_,v,hv,iv⟩ := m
  refine F.keep (s := F.s p v) ⟨iv,(F.after p v).2⟩ ?_
  unfold Rotated at hv
  rw [dist_eq_norm,dist_eq_norm,hv,norm_mul,Complex.norm_I,one_mul]
  rfl

theorem strict_order (d : Second Γ H) {p : ↥F.live × I} (m : p ∈ F.upper H)
    (lo : 0 < p.2) (hi : p.2 < 1) :
    F.b p.1 < F.mark p ∧ F.mark p < F.c p.1 ∧
      ∃ s ∈ Ioo (F.c p.1) (F.d p.1), F.Rotated p s := by
  obtain ⟨k,v,hv,iv⟩ := m
  obtain ⟨s,hs,rot⟩ := d.genuine (F.d p.1) (F.mark p) k
  have eq := F.unique (F.after _ v) (Ioo_subset_Icc_self hs) hv rot
  rw [eq] at iv
  refine ⟨(F.strict p lo hi).1,(F.strict p lo hi).2,s,⟨iv.lt_of_ne ?_,hs.2⟩,rot⟩
  rintro rfl
  exact lo.ne' (F.at_start rot)

theorem upper_spans [CompactSpace K] [PreconnectedSpace ↥F.live]
    (e : F.Ends H) (d : Second Γ H) :
    Spans (fun p : F.upper H => p.val.2) := by
  apply (F.passage e).spans (F.order_closed d).1 (F.order_closed d).2 _
    (fun _ m => F.both_start m) (F.before_end d) (fun _ m => F.retain m) F.keep_last
  intro p h
  obtain ⟨s,hs,rot⟩ := d.genuine (F.d p.1) (F.mark p) h
  obtain ⟨v,rfl⟩ := F.exists_s p hs
  rcases le_total (F.c p.1) (F.s p v) with l|l
  · exact .inl ⟨h,v,rot,l⟩
  exact .inr ⟨h,v,rot,l⟩

end SquarePeg.Encounter.Frame
