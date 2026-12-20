import SquarePeg.RunDifference

/-!
# One global family receives both local counts

On a short strip and a containing strip use the same contact equation.
The global endpoints can be connected off the global jump. The local
index then forces two local supported components inside one global
component. No connectedness of the intersection of the component with
the short strip is asserted.
-/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

variable {r : Plane → ℝ} {j k : Plane → ℤ} {p q : Plane} {T G : Set Plane}

def Captures (r : Plane → ℝ) (j : Plane → ℤ) (p q : Plane) (T K : Set Plane) : Prop :=
  ∀ A ⊆ T, IsCompact A → ∃ w : Window r j p q,
    w.D ⊆ T ∧ A ⊆ interior w.D ∧ w.receives K

def Exhausted (K : Set Plane) : Prop :=
  IsConnected K ∧ ∃ L : ℕ → Set Plane, Monotone L ∧
    (∀ n, IsCompact (L n) ∧ IsConnected (L n)) ∧ K = ⋃ n, L n

theorem transfer (w : Window r j p q) (nz : w.test.weight.val univ ≠ 0)
    (V : ℕ → Window r k p q) (grow : ∀ n, (V n).D ⊆ (V (n+1)).D)
    (sub : ∀ n, w.D ⊆ (V n).D) :
    ∃ K, Exhausted K ∧ (∀ z ∈ K, ∃ n, z ∈ (V n).D ∧ r z = 0) ∧
      ∀ n, ∃ x ∈ (w.send (V n) (sub n)).support,
        (V n).position '' connectedComponent x ⊆ K := by
  let s : Stages (fun n => (V n).Z) ℤ :=
    ⟨fun n => (V n).inc _ (grow n),fun n => (V n).inc_cont _ (grow n),
      fun n => w.send (V n) (sub n),nz,fun _ _ _ => rfl⟩
  obtain ⟨x,hx⟩ := s.common_support
  let L := fun n => (V n).position '' connectedComponent (s.up n x)
  have m : Monotone L := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨s.step n z,(s.cont n).mapsTo_connectedComponent (s.up n x) hz,rfl⟩
  have c (n) : IsCompact (L n) ∧ IsConnected (L n) :=
    ⟨isClosed_connectedComponent.isCompact.image (V n).continuous_position,
      isConnected_connectedComponent.image _ (V n).continuous_position.continuousOn⟩
  obtain ⟨z,hz⟩ := (c 0).2.nonempty
  refine ⟨⋃ n, L n,⟨⟨⟨z,mem_iUnion.mpr ⟨0,hz⟩⟩,?_⟩,L,m,c,rfl⟩,?_,
    fun n => ⟨s.up n x,hx n,subset_iUnion L n⟩⟩
  · exact isPreconnected_iUnion ⟨z,mem_iInter.mpr fun n => m (Nat.zero_le n) hz⟩
      fun n => (c n).2.isPreconnected
  intro y hy
  obtain ⟨n,t,_,rfl⟩ := mem_iUnion.mp hy
  exact ⟨n,t.val.property,t.property⟩

/-- After choosing a short window, one can still enlarge the full
window arbitrarily. The supported component in that window belongs
to the same fixed set K for all of these choices. -/
def Sustains (r : Plane → ℝ) (j k : Plane → ℤ) (p q : Plane)
    (T G K : Set Plane) : Prop :=
  ∀ A ⊆ T, IsCompact A → ∃ w : Window r j p q,
    w.D ⊆ T ∧ A ⊆ interior w.D ∧
    ∀ B ⊆ G, IsCompact B → ∃ v : Window r k p q, v.D ⊆ G ∧ B ⊆ interior v.D ∧
      ∃ s : w.D ⊆ v.D, ∃ ξ ∈ (w.send v s).support, v.position '' connectedComponent ξ ⊆ K

theorem Sustains.captures {K : Set Plane} (h : Sustains r j k p q T G K) :
    Captures r j p q T K := by
  intro A t c
  obtain ⟨w,sub,i,g⟩ := h _ t c
  obtain ⟨v,_,_,s,x,a,l⟩ := g _ (empty_subset G) isCompact_empty
  exact ⟨w,sub,i,w.receives_mono (w.receive v s _ (fun _ _ => rfl) a) l⟩

def Window.negate (v : Window r k p q) : Window r (-k) p q :=
  ⟨v.D,v.compact,v.convex,v.left,v.right,v.cont,v.charge.neg⟩

theorem sustain_both (hr : Continuous r) (ot : IsOpen T) (ct : Convex ℝ T)
    (og : IsOpen G) (cg : Convex ℝ G) (st : T ⊆ G)
    (hp : p ∈ T) (hq : q ∈ T)
    (hj : ContinuousOn j {z ∈ T | r z = 0}) (hk : ContinuousOn k {z ∈ G | r z = 0})
    (nz : ∀ w : Window r j p q, w.D ⊆ T → w.test.weight.val univ ≠ 0)
    {S : Set Plane} (ss : S ⊆ G) (cs : IsCompact S) (f : Free r k S p q) :
    ∃ K, Exhausted K ∧ K ⊆ {z ∈ G | r z = 0} ∧
      Sustains r j k p q T G K ∧ Sustains r (j-k) (-k) p q T G K := by
  obtain ⟨W,wt,_,wc⟩ := windows ot ct hp hq hr hj
  obtain ⟨V,vg,vm,vc⟩ := windows og cg (st hp) (st hq) hr hk
  obtain ⟨m,cover⟩ := vc _ (union_subset ss ((wt 0).trans st)) (cs.union (W 0).compact)
  have mono : Monotone (fun n => (V n).D) := monotone_nat_of_le_succ vm
  let U := fun n => V (m+n)
  have inc (n) : (U n).D ⊆ (U (n+1)).D := vm _
  have l (n) : S ∪ (W 0).D ⊆ (U n).D :=
    (cover.trans interior_subset).trans (mono (Nat.le_add_right m n))
  obtain ⟨K,e,b,det⟩ := transfer (W 0) (nz _ (wt 0)) U inc
    (fun n => subset_union_right.trans (l n))
  have together (A) (at' : A ⊆ T) (a : IsCompact A) :
      ∃ i, A ⊆ interior (W i).D ∧ (W 0).D ⊆ (W i).D ∧
        ∀ B ⊆ G, IsCompact B → ∃ n, B ⊆ interior (U n).D ∧
          ∃ z : (W i).D ⊆ (U n).D, ∃ x ∈ ((W i).send (U n) z).support,
            x ∈ (((W i).difference (U n) z).send (U n) z).support ∧
            (U n).position '' connectedComponent x ⊆ K := by
    obtain ⟨i,d⟩ := wc _ (union_subset at' (wt 0)) (a.union (W 0).compact)
    have y : (W 0).D ⊆ (W i).D := subset_union_right.trans (d.trans interior_subset)
    refine ⟨i,subset_union_left.trans d,y,?_⟩
    intro B s c
    obtain ⟨n,h⟩ := vc _ (union_subset s ((wt i).trans st)) (c.union (W i).compact)
    have h' : B ∪ (W i).D ⊆ interior (U n).D :=
      h.trans (interior_mono (mono (Nat.le_add_left n m)))
    have z : (W i).D ⊆ (U n).D := subset_union_right.trans (h'.trans interior_subset)
    obtain ⟨x,hx,u⟩ := det n
    have eq := (W 0).agree (U n) (subset_union_right.trans (l n)) (W i) y z
    have m₁ : x ∈ ((W i).send (U n) z).support := by
      intro L cl t
      obtain ⟨M,o,i,nz⟩ := hx L cl t
      exact ⟨M,o,i,by rwa [← eq M o]⟩
    refine ⟨n,subset_union_left.trans h',z,x,m₁,?_,u⟩
    intro L cl t
    obtain ⟨M,o,i',nz⟩ := m₁ L cl t
    exact ⟨M,o,i',by rwa [← (W i).translate (U n) z (f.mono (subset_union_left.trans (l n))) M o]⟩
  refine ⟨K,e,?_,?_,?_⟩
  · intro z hz
    obtain ⟨n,m,c⟩ := b z hz
    exact ⟨vg _ m,c⟩
  · intro A t c
    obtain ⟨i,u,_,h⟩ := together A t c
    refine ⟨W i,wt i,u,?_⟩
    intro B r l
    obtain ⟨n,v,z,x,w,_,s⟩ := h B r l
    exact ⟨U n,vg _,v,z,x,w,s⟩
  intro A t c
  obtain ⟨i,u,_,h⟩ := together A t c
  obtain ⟨n,_,z,_⟩ := h _ (empty_subset G) isCompact_empty
  refine ⟨(W i).difference (U n) z,wt i,u,?_⟩
  intro B r l
  obtain ⟨j,v,t,x,_,w,s⟩ := h B r l
  exact ⟨(U j).negate,vg _,v,t,x,w,s⟩

theorem both (hr : Continuous r) (ot : IsOpen T) (ct : Convex ℝ T)
    (og : IsOpen G) (cg : Convex ℝ G) (st : T ⊆ G)
    (hp : p ∈ T) (hq : q ∈ T)
    (hj : ContinuousOn j {z ∈ T | r z = 0}) (hk : ContinuousOn k {z ∈ G | r z = 0})
    (nz : ∀ w : Window r j p q, w.D ⊆ T → w.test.weight.val univ ≠ 0)
    {S : Set Plane} (ss : S ⊆ G) (cs : IsCompact S) (f : Free r k S p q) :
    ∃ K, Exhausted K ∧ K ⊆ {z ∈ G | r z = 0} ∧
      Captures r j p q T K ∧ Captures r (j-k) p q T K := by
  obtain ⟨K,e,s,l,u⟩ := sustain_both hr ot ct og cg st hp hq hj hk nz ss cs f
  exact ⟨K,e,s,l.captures,u.captures⟩

end SquarePeg.Run
