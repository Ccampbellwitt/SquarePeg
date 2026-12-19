import SquarePeg.JumpLift
import SquarePeg.ContactPasting

/-! Weak radial signs kill every localized jump on an isolating clopen. -/
namespace SquarePeg.Run
open Set Filter Topology Real RelativePhase SidePasting
open scoped unitInterval

private theorem isolate {X : Type*} [MetricSpace X] [CompactSpace X]
    {K O : Set X} (hk : IsCompact K) (ho : IsOpen O)
    (h : ∀ x ∈ K, connectedComponent x ⊆ O) :
    ∃ V, IsClopen V ∧ K ⊆ V ∧ V ⊆ O := by
  apply hk.induction_on (p := fun S => ∃ V, IsClopen V ∧ S ⊆ V ∧ V ⊆ O)
  · exact ⟨∅, isClopen_empty, Subset.rfl, empty_subset _⟩
  · rintro _ _ hst ⟨V,hv,ht,hs⟩
    exact ⟨V,hv,hst.trans ht,hs⟩
  · rintro _ _ ⟨V,hv,ht,hs⟩ ⟨W,hw,hu,hr⟩
    exact ⟨V ∪ W,hv.union hw,union_subset_union ht hu,union_subset hs hr⟩
  · intro x hx
    obtain ⟨V,hv,hxv,hvo⟩ := clopen_neighborhood ho (h x hx)
    exact ⟨V,mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds hxv),V,hv,Subset.rfl,hvo⟩

/-- A weight supported at zeros with a consistent weak side has a real
lift obtained by assigning the corresponding one-sided value at zeros. -/
theorem weak_null {f w : I → ℝ} (hf : Continuous f) (hw : Continuous w)
    (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hint : ∀ x, f x = 0 → ∃ n : ℤ, w x = n)
    {U V : Set I} (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hp : ∀ x ∈ U, 0 ≤ f x) (hn : ∀ x ∈ V, f x ≤ 0)
    (hs : ∀ x, f x = 0 → w x ≠ 0 → x ∈ U ∪ V) :
    ¬ Essential {0,1} (fun x => Circle.exp (2*π*takePos f w x)) := by
  classical
  let l := fun x => if 0 < f x ∨ (f x = 0 ∧ x ∈ U) then w x else 0
  have cl : Continuous l := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases lt_trichotomy (f x) 0 with h|h|h
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with y hy
      have t : f y < 0 := hy
      simp [l, not_lt.mpr t.le, t.ne]
    · by_cases z : w x = 0
      · apply Metric.continuousAt_iff.mpr
        intro ε he
        obtain ⟨δ,hd',hδ⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := x)) ε he
        refine ⟨δ,hd',fun y hy => ?_⟩
        specialize hδ hy
        rw [z] at hδ
        simp only [l,z,ite_self]
        split
        · exact hδ
        · simpa using he
      rcases hs x h z with p|p
      · apply hw.continuousAt.congr
        filter_upwards [hu.mem_nhds p] with y hy
        exact (if_pos (show 0 < f y ∨ (f y = 0 ∧ y ∈ U) from
          (hp y hy).lt_or_eq.imp_right fun e => ⟨e.symm,hy⟩)).symm
      · apply (continuousAt_const (y := (0:ℝ))).congr
        filter_upwards [hv.mem_nhds p] with y hy
        have out : y ∉ U := fun t => disjoint_left.mp hd t hy
        simp [l,out,not_lt.mpr (hn y hy)]
    · apply hw.continuousAt.congr
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact (if_pos (Or.inl (show 0 < f y from hy) :
        0 < f y ∨ (f y = 0 ∧ y ∈ U))).symm
  intro ha
  apply ha
  refine ⟨fun x => 2*π*l x,continuous_const.mul cl,?_,?_⟩
  · intro x
    by_cases h : f x = 0
    · obtain ⟨n,en⟩ := hint x h
      by_cases q : x ∈ U <;> simp [l,takePos,h,q,en,Circle.exp_two_pi_mul_int]
    · simp [l,takePos,h]
  · intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl <;> simp [l,h0,h1]

/-- The contact space can be larger than the zeros along the path.
A compact union of its components with coherent path signs admits a
clopen neighborhood on which every localized weight has zero jump. -/
theorem weak_isolation {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : I → ℝ} (hf : Continuous f)
    {j : {t : I | f t = 0} → X} (hj : Continuous j)
    {S : Set X} (hs : IsCompact S) (sat : ∀ x ∈ S, connectedComponent x ⊆ S)
    {K : Set I} (hk : K = Subtype.val '' (j ⁻¹' S))
    (sgn : I → Bool)
    (h : ∀ t ∈ K, ∀ᶠ u in 𝓝 t,
      (if sgn t then 0 ≤ f u else f u ≤ 0) ∧ (u ∈ K → sgn u = sgn t)) :
    ∃ W, IsClopen W ∧ S ⊆ W ∧ ∀ w : I → ℝ, Continuous w →
      w 0 = 0 → w 1 = 0 → (∀ x, f x = 0 → ∃ n : ℤ, w x = n) →
      (∀ x : {t : I | f t = 0}, j x ∉ W → w x = 0) →
      ¬ Essential {0,1} (fun x => Circle.exp (2*π*takePos f w x)) := by
  letI : CompactSpace {t : I | f t = 0} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hf continuous_const).isCompact
  have ck : IsClosed K := by
    rw [hk]
    exact ((hs.isClosed.preimage hj).isCompact.image continuous_subtype_val).isClosed
  let A := fun b => {t : I | t ∈ K ∧ sgn t = b}
  have ca (b : Bool) : IsClosed (A b) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    by_cases tk : t ∈ K
    · filter_upwards [h t tk] with u hu
      exact fun (p : u ∈ A b) => ht ⟨tk,(hu.2 p.1).symm.trans p.2⟩
    · filter_upwards [ck.isOpen_compl.mem_nhds tk] with u hu
      exact fun (p : u ∈ A b) => hu p.1
  have dis : Disjoint (A true) (A false) := by
    exact disjoint_left.mpr fun _ p q => (by decide : true ≠ false) (p.2.symm.trans q.2)
  obtain ⟨U,V,hu,hv,hU,hV,hd⟩ := normal_separation (ca true) (ca false) dis
  let P := U ∩ interior {t | 0 ≤ f t}
  let N := V ∩ interior {t | f t ≤ 0}
  have op : IsOpen P := hu.inter isOpen_interior
  have on' : IsOpen N := hv.inter isOpen_interior
  have cov : K ⊆ P ∪ N := by
    intro t ht
    cases e : sgn t
    · right
      refine ⟨hV ⟨ht,e⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [h t ht] with u h'
      simpa [e] using h'.1
    · left
      refine ⟨hU ⟨ht,e⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [h t ht] with u h'
      simpa [e] using h'.1
  let T := (Subtype.val : {t : I | f t = 0} → I) ⁻¹' (P ∪ N)ᶜ
  have ct : IsCompact T :=
    ((op.union on').isClosed_compl.preimage continuous_subtype_val).isCompact
  have hsub : S ⊆ (j '' T)ᶜ := by
    rintro _ hx ⟨t,ht,rfl⟩
    exact ht (cov (hk.symm ▸ (show t.val ∈ Subtype.val '' (j ⁻¹' S) from ⟨t,hx,rfl⟩)))
  obtain ⟨W,hw,ws,wo⟩ := isolate hs (ct.image hj).isClosed.isOpen_compl
    (fun x hx => (sat x hx).trans hsub)
  refine ⟨W,hw,ws,fun w cw h0 h1 hi hz => weak_null hf cw h0 h1 hi op on'
    (hd.mono inter_subset_left inter_subset_left)
    (fun x p => (interior_subset p.2 : x ∈ {t | 0 ≤ f t})) (fun x p => (interior_subset p.2 : x ∈ {t | f t ≤ 0})) ?_⟩
  intro t ht hn
  apply Classical.byContradiction; intro hbad
  let z : {t : I | f t = 0} := ⟨t,ht⟩
  exact hn (hz z fun h' => wo h' ⟨z,hbad,rfl⟩)

end SquarePeg.Run
