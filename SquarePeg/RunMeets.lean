import SquarePeg.RunGlobal

/-!
# A captured family meets every compact comparison

Endpoints can move through either exterior component independently.
Only the extra connections in the open exterior sector use paths.
-/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

variable {r : Plane → ℝ} {j : Plane → ℤ} {p q : Plane} {T K S : Set Plane}

/-- Every supported component has to meet a compact comparison. -/
theorem Window.meet (w : Window r j p q) (h : w.receives K)
    (s : S ⊆ w.D) (c : IsCompact S) (l : IsPreconnected S) (m : p ∈ S) (n : q ∈ S) :
    ∃ z ∈ K ∩ S, r z = 0 ∧ j z ≠ 0 := by
  obtain ⟨L,u,x,hx,rfl⟩ := h
  have off (V : Set w.Z) (v : IsClopen V) (d : Disjoint V (w.position ⁻¹' S)) :
      w.test.weight.val V = 0 := by
    let f : S → w.D := fun z => ⟨z,s z.property⟩
    have cf : Continuous f := continuous_subtype_val.subtype_mk _
    haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp l
    apply w.test.off v (isPreconnected_range cf) (show w.test.p ∈ range f from ⟨⟨p,m⟩,rfl⟩)
      (show w.test.q ∈ range f from ⟨⟨q,n⟩,rfl⟩)
    intro z hz vz
    obtain ⟨y,e⟩ := hz
    exact False.elim (disjoint_left.mp d vz (show z.val.val ∈ S by rw [← e]; exact y.property))
  obtain ⟨y,b,g⟩ :=
    w.test.weight.meets hx (c.isClosed.preimage w.continuous_position) off
  exact ⟨w.position y,⟨u ⟨y,b,rfl⟩,g⟩,y.property,
    w.test.active (w.test.weight.saturated hx b)⟩

theorem Captures.meet (h : Captures r j p q T K)
    (s : S ⊆ T) (c : IsCompact S) (l : IsPreconnected S) (m : p ∈ S) (n : q ∈ S) :
    ∃ z ∈ K ∩ S, r z = 0 ∧ j z ≠ 0 := by
  obtain ⟨w,_,a,b⟩ := h _ s c
  exact w.meet b (a.trans interior_subset) c l m n

def Links (r : Plane → ℝ) (T : Set Plane) (p u : Plane) :=
  ∃ A ⊆ T, IsCompact A ∧ IsPreconnected A ∧ p ∈ A ∧ u ∈ A ∧ ∀ z ∈ A, r z < 0

theorem links (o : IsOpen T) (cr : Continuous r) (m : p ∈ S) (n : q ∈ S)
    (s : S ⊆ T) (c : IsPreconnected S) (e : ∀ z ∈ S, r z < 0) : Links r T p q := by
  let U := T ∩ {x | r x < 0}
  have op : IsOpen U := o.inter (isOpen_lt cr continuous_const)
  have sub : S ⊆ U := fun z hz => ⟨s hz,e z hz⟩
  have a := mem_connectedComponentIn (sub m)
  have b := c.subset_connectedComponentIn m sub n
  have pc : IsPathConnected (connectedComponentIn U p) :=
    op.connectedComponentIn.isConnected_iff_isPathConnected.mp
      ⟨⟨p,a⟩,isPreconnected_connectedComponentIn⟩
  have j := pc.joinedIn p a q b
  have g : range j.somePath ⊆ U := by
    rintro _ ⟨t,rfl⟩
    exact connectedComponentIn_subset U p (j.somePath_mem t)
  exact ⟨range j.somePath,g.trans inter_subset_left,isCompact_range j.somePath.continuous,
    isPreconnected_range j.somePath.continuous,⟨0,j.somePath.source⟩,
    ⟨1,j.somePath.target⟩,fun _ h => (g h).2⟩

theorem Links.free (h : Links r T p q) (j : Plane → ℤ) :
    ∃ A ⊆ T, IsCompact A ∧ Free r j A p q := by
  obtain ⟨A,s,c,l,m,n,e⟩ := h
  exact ⟨A,s,c,A,Subset.rfl,l,m,n,fun _ hz h => ((e _ hz).ne h).elim⟩

theorem Captures.join (h : Captures r j p q T K)
    {u v : Plane} (l : Links r T p u) (m : Links r T q v)
    (s : S ⊆ T) (c : IsCompact S) (t : IsPreconnected S) (a : u ∈ S) (b : v ∈ S) :
    ∃ z ∈ K ∩ S, r z = 0 ∧ j z ≠ 0 := by
  obtain ⟨A,sa,ca,pa,p₀,u₀,na⟩ := l
  obtain ⟨B,sb,cb,pb,q₀,v₀,nb⟩ := m
  have t' : IsPreconnected ((A ∪ S) ∪ B) :=
    (pa.union u u₀ a t).union v (.inr b) v₀ pb
  obtain ⟨z,⟨zk,f⟩,e,w⟩ := h.meet (union_subset (union_subset sa s) sb)
    ((ca.union c).union cb) t' (.inl (.inl p₀)) (.inr q₀)
  exact ⟨z,⟨zk,(f.resolve_right (fun x => (nb _ x).ne e)).resolve_left
    (fun x => (na _ x).ne e)⟩,e,w⟩

end SquarePeg.Run
