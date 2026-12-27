import SquarePeg.ForceComponent
import Mathlib.Data.Finset.Max

/-! A single point selecting nested forcing components over a range of levels. -/
noncomputable section
namespace SquarePeg.CompactAnchor
open Set ForceComponent
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

theorem closed_anchors {K : Set X} {R : X → I → I → Prop} (ck : IsCompact K)
    (closed : ∀ f g : X → I, Continuous f → Continuous g →
      IsClosed {x ∈ K | R x (f x) (g x)}) :
    IsClosed {x ∈ K | Forces (connectedComponentIn K x) R} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let A : Set K := {x | Forces (connectedComponentIn K x.val) R}
  have ca : IsClosed A := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    change ¬ Forces (connectedComponentIn K x.val) R at hx
    unfold Forces at hx
    push_neg at hx
    obtain ⟨f,g,cf,cg,bad⟩ := hx
    let B : Set K := Subtype.val ⁻¹' {y ∈ K | R y (f y) (g y)}
    have cb : IsClosed B := (closed f g cf cg).preimage continuous_subtype_val
    have dis : Disjoint (connectedComponent x) B := by
      refine disjoint_left.mpr (fun y hy hB => bad y.val ?_ hB.2)
      rw [connectedComponentIn_eq_image x.property]
      exact ⟨y,hy,rfl⟩
    obtain ⟨V,hV,inc,away⟩ :=
      (OuterArc.clopen_separation_iff (isClosed_singleton (x := x)) cb).mpr
        (by simpa using dis)
    refine ⟨V,?_,hV.isOpen,inc (mem_singleton x)⟩
    intro y hy hgood
    obtain ⟨z,hz,hr⟩ := hgood f g cf cg
    rw [connectedComponentIn_eq_image y.property] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have sub : connectedComponent y ⊆ V := by
      rw [connectedComponent_eq_iInter_isClopen]
      exact iInter_subset (fun U : {S : Set K // IsClopen S ∧ y ∈ S} => U.val)
        ⟨V,hV,hy⟩
    exact disjoint_left.mp away (sub hw) ⟨w.property,hr⟩
  have eq : {x ∈ K | Forces (connectedComponentIn K x) R} = Subtype.val '' A := by
    ext x
    constructor
    · rintro ⟨hx,hf⟩
      exact ⟨⟨x,hx⟩,hf,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
  rw [eq]
  exact (ca.isCompact.image continuous_subtype_val).isClosed

theorem anchor {K : ℝ → Set X} {R : ℝ → X → I → I → Prop} {T : Set X} {M : ℝ}
    (hM : 0 < M) (ct : IsCompact T) (_anti : AntitoneOn K (Ioo 0 M))
    (ck : ∀ m ∈ Ioo 0 M, IsCompact (K m))
    (closed : ∀ m ∈ Ioo 0 M, ∀ f g : X → I, Continuous f → Continuous g →
      IsClosed {x ∈ K m | R m x (f x) (g x)})
    (h : ∀ m ∈ Ioo 0 M, Forces (K m) (R m))
    (transfer : ∀ m ∈ Ioo 0 M, ∀ n ∈ Ioo 0 M, m ≤ n → ∀ S ⊆ K m,
      Forces S (R m) → Forces (S ∩ K n) (R n))
    (hits : ∀ m ∈ Ioo 0 M, ∀ S ⊆ K m, IsCompact S → IsConnected S →
      Forces S (R m) → (S ∩ T).Nonempty) :
    ∃ x ∈ T, ∀ m ∈ Ioo 0 M, x ∈ K m ∧ Forces (connectedComponentIn (K m) x) (R m) := by
  classical
  let J := Ioo (0 : ℝ) M
  let A := fun i : J => {x ∈ K i.val | Forces (connectedComponentIn (K i.val) x) (R i.val)}
  have ca : ∀ i, IsClosed (A i) :=
    fun i => closed_anchors (ck _ i.property) (closed _ i.property)
  have finite : ∀ u : Finset J, ∀ i : J, (∀ j ∈ u, i ≤ j) →
      ∀ S ⊆ K i.val, IsCompact S → Forces S (R i.val) →
        ∃ x ∈ S ∩ T, ∀ j ∈ u, x ∈ A j := by
    intro u
    induction u using Finset.induction_on_min with
    | h0 =>
      intro i _ S sk cs fs
      have cl : ∀ f g : X → I, Continuous f → Continuous g →
          IsClosed {x ∈ S | R i.val x (f x) (g x)} := by
        intro f g cf cg
        have eq : {x ∈ S | R i.val x (f x) (g x)} =
            S ∩ {x ∈ K i.val | R i.val x (f x) (g x)} :=
          Set.ext fun _ => ⟨fun hx => ⟨hx.1,sk hx.1,hx.2⟩,fun hx => ⟨hx.1,hx.2.2⟩⟩
        rw [eq]
        exact cs.isClosed.inter (closed _ i.property f g cf cg)
      obtain ⟨P,ps,cp,kp,fp⟩ := component cs cl fs
      obtain ⟨x,hx,ht⟩ := hits _ i.property P (ps.trans sk) cp kp fp
      exact ⟨x,⟨ps hx,ht⟩,by simp⟩
    | step j u hj ih =>
      intro i below S sk cs fs
      have ij : i.val ≤ j.val := below j (Finset.mem_insert_self _ _)
      have fp := transfer _ i.property _ j.property ij S sk fs
      have cl : ∀ f g : X → I, Continuous f → Continuous g →
          IsClosed {x ∈ S ∩ K j.val | R j.val x (f x) (g x)} := by
        intro f g cf cg
        have c := cs.isClosed.inter (closed _ j.property f g cf cg)
        convert c using 1
        ext
        simp only [mem_setOf_eq,mem_inter_iff,and_assoc]
      obtain ⟨P,ps,cp,kp,hp⟩ := component (cs.inter_right (ck _ j.property).isClosed) cl fp
      have pj : P ⊆ K j.val := ps.trans inter_subset_right
      obtain ⟨x,⟨hx,ht⟩,rest⟩ := ih j (fun a ha => (hj a ha).le) P pj cp hp
      refine ⟨x,⟨(ps hx).1,ht⟩,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|hmem
      · refine ⟨pj hx,?_⟩
        intro f g cf cg
        obtain ⟨y,hy,hr⟩ := hp f g cf cg
        exact ⟨y,kp.isPreconnected.subset_connectedComponentIn hx pj hy,hr⟩
      · exact rest a hmem
  have nonempty : ∀ u : Finset J, (T ∩ ⋂ i ∈ u, A i).Nonempty := by
    intro u
    obtain ⟨b,hb⟩ := exists_between hM
    let v := insert (⟨b,hb⟩ : J) u
    have nv : v.Nonempty := Finset.insert_nonempty _ _
    let i := v.min' nv
    have below : ∀ j ∈ u, i ≤ j := fun j hj => v.min'_le j (Finset.mem_insert_of_mem hj)
    obtain ⟨x,⟨_,ht⟩,hh⟩ := finite u i below (K i.val) Subset.rfl
      (ck _ i.property) (h _ i.property)
    exact ⟨x,ht,mem_iInter₂.mpr hh⟩
  obtain ⟨x,ht,hx⟩ := ct.inter_iInter_nonempty A ca nonempty
  exact ⟨x,ht,fun m hm => mem_iInter.mp hx ⟨m,hm⟩⟩

end SquarePeg.CompactAnchor
end
