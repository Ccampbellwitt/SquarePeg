import SquarePeg.ArcSeparation
import SquarePeg.JumpExtension

/-! Transport a selected part of a scalar test. The starting comparison
can backtrack through the selection arbitrarily often. No winding label
or regularity on its individual hits is needed. -/

noncomputable section
namespace SquarePeg.SelectedJump
open Set LocalDegree Filter Topology

variable {X : Type*} [MetricSpace X] {f w : X → ℝ} {d e : ℝ}

private def readLeft (w : X → ℝ) (d : ℝ) (x : X) : ℤ :=
  if w x < d then 1 else 0

private theorem left_cont {x : X} (cw : Continuous w) (h : w x ≠ d) :
    ContinuousAt (readLeft w d) x := by
  rcases lt_or_gt_of_ne h with h|h
  · refine (continuousAt_const (y := (1:ℤ))).congr_of_eventuallyEq ?_
    filter_upwards [cw.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact if_pos ht
  refine (continuousAt_const (y := (0:ℤ))).congr_of_eventuallyEq ?_
  filter_upwards [cw.continuousAt.eventually (lt_mem_nhds h)] with t ht
  exact if_neg (not_lt.mpr (le_of_lt ht))

/-- At each wall the potentially discontinuous reading is the unused one. -/
private def box (cw : Continuous w)
    (low : ∀ x, w x = d → f x < 0) (high : ∀ x, w x = e → 0 < f x) :
    Potential f where
  neg := readLeft w e
  pos := readLeft w d
  cn := fun x h => (left_cont cw (fun eq => not_le.mpr (high x eq) h)).continuousWithinAt
  cp := fun x h => (left_cont cw (fun eq => not_le.mpr (low x eq) h)).continuousWithinAt

/-- Data on a connected starting comparison in a larger domain. -/
structure Window (f w : X → ℝ) (d e : ℝ) where
  K : Set X
  left : X
  right : X
  closed : IsClosed K
  conn : IsConnected K
  p : left ∈ K
  q : right ∈ K
  cont : Continuous w
  lo : w left < d
  order : d < e
  hi : e < w right
  low : ∀ x ∈ K, w x = d → f x < 0
  high : ∀ x ∈ K, w x = e → 0 < f x

variable (u : Window f w d e)

/-- Compute the increment for any global potential whose selected
zeros on this row are exactly the ones in the window. -/
theorem increment (cf : Continuous f) (P : Potential f)
    (on : ∀ z : Zeros f, z.val ∈ u.K → w z.val ∈ Ioo d e → P.jump z = 1)
    (off : ∀ z : Zeros f, z.val ∈ u.K → w z.val ∉ Ioo d e → P.jump z = 0) :
    P.index u.left u.right = 1 := by
  let v : u.K → X := Subtype.val
  have cv : Continuous v := continuous_subtype_val
  let Q := box (f := f ∘ v) (u.cont.comp cv)
    (fun x => u.low _ x.property) (fun x => u.high _ x.property)
  let p : u.K := ⟨u.left,u.p⟩
  let q : u.K := ⟨u.right,u.q⟩
  have eq : (P.pull v cv).index p q = Q.index p q := by
    haveI := isConnected_iff_connectedSpace.mp u.conn
    apply Potential.unique _ _ (cf.comp cv)
    intro z
    let y : Zeros f := ⟨v z.val,z.property⟩
    change P.jump y = readLeft w e y.val - readLeft w d y.val
    have mem : y.val ∈ u.K := z.val.property
    rcases lt_trichotomy (w y.val) d with h|h|h
    · rw [off y mem (fun a => not_le.mpr a.1 h.le)]
      simp [readLeft,h,h.trans u.order]
    · exact ((u.low _ mem h).ne y.property).elim
    by_cases hi : w y.val < e
    · rw [on y mem ⟨h,hi⟩]
      simp [readLeft,hi,not_lt.mpr h.le]
    rw [off y mem (fun a => hi a.2)]
    simp [readLeft,hi,not_lt.mpr h.le]
  change (P.pull v cv).index p q = 1
  rw [eq]
  have eqp : Q.value p = 1 := by
    unfold Potential.value
    split <;> simp [Q,box,readLeft,v,p,u.lo,u.lo.trans u.order]
  have eqq : Q.value q = 0 := by
    unfold Potential.value
    split <;> simp [Q,box,readLeft,v,q,u.hi.le,(u.order.trans u.hi).le]
  exact show Q.value p - Q.value q = 1 by rw [eqp,eqq,sub_zero]

/-- Both contacts are required on one compact set of genuine zeros. -/
def Spans (f : X → ℝ) (K T : Set X) : Prop :=
  ∃ S, IsCompact S ∧ IsConnected S ∧ (∀ x ∈ S, f x = 0) ∧
    (S ∩ K).Nonempty ∧ (S ∩ T).Nonempty

def start (u : Window f w d e) : Set X := u.K ∩ w ⁻¹' Ioo d e

/-- No connected piece of zeros through the window returns at
an unselected hit of this same comparison. -/
def Isolated (u : Window f w d e) : Prop :=
  ¬ Spans f (start u) (u.K \ start u)

variable [CompactSpace X]

/-- The second test can use connected sets for both attachments.
No parametrization of either attachment is required. -/
theorem transport (lift : Liftable X) (cf : Continuous f) (iso : Isolated u)
    {T : Set X} (ct : IsClosed T) (nt : IsPreconnected T)
    (tl : u.left ∈ T) (tr : u.right ∈ T) : Spans f (start u) T := by
  classical
  by_contra miss
  letI : CompactSpace (Zeros f) := isCompact_iff_compactSpace.mp
    (isClosed_eq cf continuous_const).isCompact
  let v : Zeros f → X := Subtype.val
  have cv : Continuous v := continuous_subtype_val
  let L := v ⁻¹' start u
  let R := v ⁻¹' ((u.K \ start u) ∪ T)
  have cl : IsClosed L := by
    have eq : L = v ⁻¹' (u.K ∩ w ⁻¹' Icc d e) := by
      ext z
      change (_ ∧ w (v z) ∈ Ioo d e) ↔ (_ ∧ w (v z) ∈ Icc d e)
      constructor
      · exact fun h => ⟨h.1,h.2.1.le,h.2.2.le⟩
      rintro ⟨h,h₁,h₂⟩
      exact ⟨h,lt_of_le_of_ne h₁ (fun eq => (u.low _ h eq.symm).ne z.property),
        lt_of_le_of_ne h₂ (fun eq => (u.high _ h eq).ne' z.property)⟩
    rw [eq]
    exact (u.closed.inter (isClosed_Icc.preimage u.cont)).preimage cv
  have cr : IsClosed R := by
    have eq : u.K \ start u = u.K \ w ⁻¹' Ioo d e := by
      ext x
      exact ⟨fun h => ⟨h.1,fun m => h.2 ⟨h.1,m⟩⟩, fun h => ⟨h.1,fun m => h.2 m.2⟩⟩
    unfold R
    rw [eq]
    exact ((u.closed.sdiff (isOpen_Ioo.preimage u.cont)).union ct).preimage cv
  have sep (x : Zeros f) (hx : x ∈ L) : Disjoint (connectedComponent x) R := by
    apply disjoint_left.mpr
    intro y hy hr
    let S := v '' connectedComponent x
    have cs : IsCompact S := isClosed_connectedComponent.isCompact.image cv
    have ns : IsConnected S := isConnected_connectedComponent.image v cv.continuousOn
    have zs : ∀ x ∈ S, f x = 0 := by rintro _ ⟨z,_,rfl⟩; exact z.property
    have first : (S ∩ start u).Nonempty := ⟨v x,⟨x,mem_connectedComponent,rfl⟩,hx⟩
    have h : v y ∈ S := ⟨y,hy,rfl⟩
    rcases hr with a|b
    · exact iso ⟨S,cs,ns,zs,first,_,h,a⟩
    exact miss ⟨S,cs,ns,zs,first,_,h,b⟩
  obtain ⟨V,hv,sub,dis⟩ := (OuterArc.clopen_separation_iff cl cr).mpr sep
  obtain ⟨P,hp⟩ := lift.realize cf
    (hv.continuous_indicator (continuous_const (y := (1:ℤ))))
  have absent (z : Zeros f) (hz : z ∈ R) : P.jump z = 0 := by
    rw [hp,indicator_of_notMem (fun m => disjoint_left.mp dis m hz)]
  have zero := P.index_zero cf nt tl tr (fun z h => absent z (Or.inr h))
  have one := increment u cf P (by
    intro z m a
    rw [hp,indicator_of_mem (sub (show z ∈ L from ⟨m,a⟩))])
    (fun z m h => absent z (Or.inl ⟨m,fun a => h a.2⟩))
  omega

/-- Three connected pieces suffice to carry the two endpoints away
from the window. The middle comparison may have arbitrary zeros. -/
theorem detour (lift : Liftable X) (cf : Continuous f) (iso : Isolated u)
    {M N T : Set X} (cm : IsCompact M) (cn : IsCompact N) (ct : IsCompact T)
    (nm : IsConnected M) (nn : IsConnected N) (nt : IsConnected T)
    (pm : u.left ∈ M) (qn : u.right ∈ N) (mt : (M ∩ T).Nonempty)
    (tn : (T ∩ N).Nonempty) (zm : ∀ x ∈ M, f x ≠ 0) (zn : ∀ x ∈ N, f x ≠ 0) :
    Spans f (start u) T := by
  have path := (nm.union mt nt).union (show ((M ∪ T) ∩ N).Nonempty by
    obtain ⟨x,xt,xn⟩ := tn
    exact ⟨x,Or.inr xt,xn⟩) nn
  obtain ⟨S,k,c,z,h,x,hx,endpt⟩ := transport u lift cf iso
    ((cm.union ct).union cn).isClosed path.isPreconnected (Or.inl (Or.inl pm)) (Or.inr qn)
  refine ⟨S,k,c,z,h,x,hx,?_⟩
  rcases endpt with (m|t)|n
  · exact (zm x m (z x hx)).elim
  · exact t
  exact (zn x n (z x hx)).elim

end SquarePeg.SelectedJump
end
