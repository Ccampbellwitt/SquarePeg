import SquarePeg.ArcReturnProtectedTips

/-! A continuum of specified common anchors. Both signed witnesses have
a positive lower bound for side length and absolute residual. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
open scoped unitInterval

def tripleMark (x : Circle) : Marks := (x,x,x)

def Avoid (u : Circle × Circle) (x : Circle) := x ≠ u.1 ∧ x ≠ u.2

theorem triple_safe {u : Circle × Circle} {x : Circle} (e : Avoid u x) :
    Away u (tripleMark x) := by
  have a (z : Circle) (n : x ≠ z) : SparseAt z (tripleMark x) :=
    ⟨fun _ => n,fun _ => n,fun _ => n⟩
  exact ⟨a _ e.1,a _ e.2⟩

def atSlot (slot : Bool) (p : MarkData) : Circle :=
  if slot then p.1.2 else rot p.1.2 p.1.1

theorem triple_hit {x : Circle} {p : MarkData} (h : gauge p (tripleMark x) = 0) :
    x = p.1.2 ∨ x = rot p.1.2 p.1.1 := by
  have g : monitor p.1.2 p.1.1 x x x = 0 := h
  simpa only [or_self] using monitor_match g

theorem fixed_slot {X : Type*} [TopologicalSpace X] {K : Set (X × MarkData)}
    {f : X → Circle} (cf : Continuous f) (con : IsPreconnected K)
    (m : ∀ p ∈ K, p.2.1.1 ∈ Ioo (0:ℝ) 1 ∧ gauge p.2 (tripleMark (f p.1)) = 0) :
    ∃ slot : Bool, ∀ p ∈ K, f p.1 = atSlot slot p.2 := by
  let L := {p : X × MarkData | f p.1 = p.2.1.2}
  let R := {p : X × MarkData | f p.1 = rot p.2.1.2 p.2.1.1}
  have ca : Continuous fun p : X × MarkData => p.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have ch : Continuous fun p : X × MarkData => p.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have cl : IsClosed L := isClosed_eq (cf.comp continuous_fst) ca
  have cr : IsClosed R := isClosed_eq (cf.comp continuous_fst) (rot_c ca ch)
  have dis : K ∩ (L ∩ R) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro p ⟨k,a,b⟩
    exact rot_ne _ (m p k).1 (Eq.trans (Eq.symm b) a)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp con L R cl cr
      (fun p hp => triple_hit (m p hp).2) dis with h|h
  · exact ⟨true,fun _ hp => h hp⟩
  exact ⟨false,fun _ hp => h hp⟩

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}
  {inside : Bool} {u v : Circle × Circle}
  {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]

def Anchored (γ : Circle → ℂ) (ρ : ℂ → ℝ) (inside dir slot : Bool) (d : ℝ)
    (x : Circle) (p : MarkData) :=
  Good γ ρ inside dir p ∧ d ≤ strength γ ρ p ∧ x = atSlot slot p

theorem anchors_one_sign (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (ends : Tips γ ρ inside u)
    {f : X → Circle} (cf : Continuous f) (safe : ∀ x, Avoid u (f x)) :
    ∃ (dir slot : Bool) (d : ℝ) (K : Set (X × MarkData)), 0 < d ∧
      IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, Anchored γ ρ inside dir slot d (f p.1) p.2) ∧ ∀ x, ∃ j, (x,j) ∈ K := by
  let F := fun x => tripleMark (f x)
  have cF : Continuous F := cf.prodMk (cf.prodMk cf)
  obtain ⟨dir,S,d,r⟩ := prepare_sweep c inj cr ends (isCompact_range cF)
    (by rintro _ ⟨x,rfl⟩; exact triple_safe (safe x))
  obtain ⟨K,ck,cn,hits,onto⟩ := match_on_ready r cF (fun x => mem_range_self x)
  have data (p) (hp : p ∈ K) := r.2.2.2.1 _ (hits p hp).1
  obtain ⟨slot,hs⟩ := fixed_slot cf cn.isPreconnected
    (fun p hp => ⟨(data p hp).1.1,(hits p hp).2⟩)
  exact ⟨dir,slot,d,K,r.2.2.1,ck,cn,fun p hp =>
    ⟨(data p hp).1,(data p hp).2,hs p hp⟩,onto⟩

def JointCover (γ : Circle → ℂ) (ρ : ℂ → ℝ) {M : Type*} [MetricSpace M] (f : M → Circle) :=
  ∃ (dir a b : Bool) (d : ℝ) (K : Set (M × MarkData × MarkData)), 0 < d ∧
    IsCompact K ∧ IsConnected K ∧
    (∀ p ∈ K, Anchored γ ρ true dir a d (f p.1) p.2.1 ∧
      Anchored γ ρ false false b d (f p.1) p.2.2) ∧ ∀ x, ∃ i j, (x,i,j) ∈ K

theorem anchors_both_signs (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (left : Tips γ ρ true u) (right : Tips γ ρ false v)
    {f : X → Circle} (cf : Continuous f) (safe : ∀ x, Avoid u (f x) ∧ Avoid v (f x)) :
    JointCover γ ρ f := by
  obtain ⟨dir,a,d,K,dp,ck,cn,hit,onto⟩ :=
    anchors_one_sign c inj cr left cf (fun x => (safe x).1)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp cn
  have cF : Continuous fun p : K => f p.val.1 :=
    cf.comp (continuous_fst.comp continuous_subtype_val)
  obtain ⟨_,b,e,L,ep,cl,nl,m,all⟩ :=
    anchors_one_sign c inj cr right cF (fun p => (safe _).2)
  let g := fun p : K × MarkData => (p.1.val.1,p.1.val.2,p.2)
  have cg : Continuous g :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨dir,a,b,min d e,g '' L,lt_min dp ep,cl.image cg,nl.image _ cg.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨k,t,s⟩ := hit _ p.1.property
    obtain ⟨k',t',s'⟩ := m p hp
    exact ⟨⟨k,(min_le_left _ _).trans t,s⟩,
      ⟨⟨k'.1,k'.2⟩,(min_le_right _ _).trans t',s'⟩⟩
  intro x
  obtain ⟨i,hi⟩ := onto x
  obtain ⟨j,hj⟩ := all ⟨(x,i),hi⟩
  exact ⟨i,j,(⟨(x,i),hi⟩,j),hj,rfl⟩

theorem four_possible_exceptions (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) :
    ∃ u v : Circle × Circle, ∀ (A : Set Circle), IsCompact A → IsConnected A →
      (∀ x ∈ A, Avoid u x ∧ Avoid v x) → JointCover γ ρ (@Subtype.val Circle (· ∈ A)) := by
  obtain ⟨u,h⟩ := get_tips c inj cr pos bd miss wrap true
  obtain ⟨v,k⟩ := get_tips c inj cr pos bd miss wrap false
  refine ⟨u,v,?_⟩
  intro A ca na safe
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp ca
  haveI : ConnectedSpace A := isConnected_iff_connectedSpace.mp na
  exact anchors_both_signs c inj cr h k continuous_subtype_val (fun x => safe _ x.property)

end SquarePeg.ArcReturn
