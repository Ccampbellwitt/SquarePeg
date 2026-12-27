import SquarePeg.CrossingMask
import Mathlib.Order.Zorn
import Mathlib.Topology.Order.ProjIcc

/-! Localization of simultaneous coincidence tests to a single continuum. -/

noncomputable section
namespace SquarePeg.ForceComponent
open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

def Forces (S : Set X) (R : X → I → I → Prop) : Prop :=
  ∀ f g : X → I, Continuous f → Continuous g → ∃ x ∈ S, R x (f x) (g x)

private theorem paste {A B : Set X} (ca : IsClosed A) (cb : IsClosed B)
    (hd : Disjoint A B) {f g : X → I} (cf : Continuous f) (cg : Continuous g) :
    ∃ u : X → I, Continuous u ∧ EqOn u f A ∧ EqOn u g B := by
  obtain ⟨w,hw₀,hw₁,_⟩ := exists_continuous_zero_one_of_isClosed ca cb hd
  let v : X → ℝ := fun x => (1-w x)*(f x : ℝ) + w x*(g x : ℝ)
  have cv : Continuous v :=
    ((continuous_const.sub w.continuous).mul (continuous_subtype_val.comp cf)).add
      (w.continuous.mul (continuous_subtype_val.comp cg))
  refine ⟨fun x => projIcc 0 1 zero_le_one (v x), continuous_projIcc.comp cv, ?_, ?_⟩
  · intro x hx
    have he : v x = (f x : ℝ) := by simp [v,hw₀ hx]
    simp only [he,projIcc_val]
  · intro x hx
    have he : v x = (g x : ℝ) := by simp [v,hw₁ hx]
    simp only [he,projIcc_val]

private theorem split_forces {S A B : Set X} {R : X → I → I → Prop}
    (h : Forces S R) (ca : IsClosed A) (cb : IsClosed B)
    (hd : Disjoint A B) (cover : S ⊆ A ∪ B) : Forces A R ∨ Forces B R := by
  by_contra! hn
  obtain ⟨ha,hb⟩ := hn
  unfold Forces at ha hb
  push_neg at ha hb
  obtain ⟨f,g,cf,cg,hfg⟩ := ha
  obtain ⟨u,v,cu,cv,huv⟩ := hb
  obtain ⟨p,cp,pa,pb⟩ := paste ca cb hd cf cu
  obtain ⟨q,cq,qa,qb⟩ := paste ca cb hd cg cv
  obtain ⟨x,hx,hr⟩ := h p q cp cq
  rcases cover hx with h₀|h₁
  · rw [pa h₀,qa h₀] at hr
    exact hfg x h₀ hr
  · rw [pb h₁,qb h₁] at hr
    exact huv x h₁ hr

/-- Each test has a closed witness set on the ambient compact space.
A minimal compact forcing set remains forcing under every pair of tests
and cannot be partitioned into two nonempty closed parts. -/
theorem component {K : Set X} {R : X → I → I → Prop} (ck : IsCompact K)
    (closed : ∀ f g : X → I, Continuous f → Continuous g →
      IsClosed {x ∈ K | R x (f x) (g x)}) (h : Forces K R) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ Forces S R := by
  classical
  let F := {S : Set X | S ⊆ K ∧ IsClosed S ∧ Forces S R}
  have chain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ F, ∀ s ∈ c, lb ⊆ s := by
    intro c hc ch ne
    letI : Nonempty c := ne.to_subtype
    let L := ⋂ i : c, (i : Set X)
    have sub : ∀ s ∈ c, L ⊆ s := fun s hs => iInter_subset (fun i : c => i.val) ⟨s,hs⟩
    obtain ⟨s,hs⟩ := ne
    refine ⟨L,⟨(sub s hs).trans (hc hs).1,
      isClosed_iInter (fun i : c => (hc i.property).2.1),?_⟩,sub⟩
    intro f g cf cg
    let T := fun i : c => i.val ∩ {x ∈ K | R x (f x) (g x)}
    have ct : ∀ i, IsClosed (T i) :=
      fun i => (hc i.property).2.1.inter (closed f g cf cg)
    have kt : ∀ i, IsCompact (T i) :=
      fun i => ck.of_isClosed_subset (ct i) (fun _ hx => hx.2.1)
    have nt : ∀ i, (T i).Nonempty := by
      intro i
      obtain ⟨x,hx,hr⟩ := (hc i.property).2.2 f g cf cg
      exact ⟨x,hx,(hc i.property).1 hx,hr⟩
    have dt : Directed (· ⊇ ·) T := by
      intro i j
      rcases ch.total i.property j.property with ij|ji
      · exact ⟨i,Subset.rfl,inter_subset_inter_left _ ij⟩
      · exact ⟨j,inter_subset_inter_left _ ji,Subset.rfl⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      T dt nt kt ct
    exact ⟨x,mem_iInter.mpr (fun i => (mem_iInter.mp hx i).1),
      (mem_iInter.mp hx ⟨s,hs⟩).2.2⟩
  obtain ⟨S,sk,⟨_,cs,fs⟩,hm⟩ := zorn_superset_nonempty F chain K ⟨Subset.rfl,ck.isClosed,h⟩
  obtain ⟨x,hx,_⟩ := fs (fun _ => 0) (fun _ => 0) continuous_const continuous_const
  refine ⟨S,sk,ck.of_isClosed_subset cs sk,⟨⟨x,hx⟩,?_⟩,fs⟩
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro u v cu cv cov empty
  have dis : Disjoint (S ∩ u) (S ∩ v) := by
    refine disjoint_left.mpr (fun z hu hv => ?_)
    have hz : z ∈ S ∩ (u ∩ v) := ⟨hu.1,hu.2,hv.2⟩
    rw [empty] at hz
    exact hz
  have cover : S ⊆ (S ∩ u) ∪ (S ∩ v) := by
    intro z hz
    exact (cov hz).imp (fun hu => ⟨hz,hu⟩) (fun hv => ⟨hz,hv⟩)
  rcases split_forces fs (cs.inter cu) (cs.inter cv) dis cover with l|r
  · have t : S ⊆ S ∩ u := hm ⟨inter_subset_left.trans sk,cs.inter cu,l⟩ inter_subset_left
    exact Or.inl (t.trans inter_subset_right)
  · have t : S ⊆ S ∩ v := hm ⟨inter_subset_left.trans sk,cs.inter cv,r⟩ inter_subset_left
    exact Or.inr (t.trans inter_subset_right)

end SquarePeg.ForceComponent
end
