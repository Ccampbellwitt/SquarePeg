import SquarePeg.RunCollar
import SquarePeg.RootProjection

/-!
# A full running-radius level between two free ends

The limiting diagonal parameters may be different. Each end is
connected only on its own side. There is no chosen first root in
the parameter rectangle and the level need not be a path.
-/
noncomputable section
namespace SquarePeg.Run
open Set Filter Topology
open scoped unitInterval

variable {T : Set Plane} {p q : Plane} {a b : ℝ} {Q r : Plane → ℝ} {j : Plane → ℤ}

/-- Within the chart the ends may meet inactive zeros. -/
def End (r : Plane → ℝ) (j : Plane → ℤ) (T : Set Plane) (p : Plane) (a : ℝ) : Prop :=
  ∃ S ⊆ T, IsPreconnected S ∧ p ∈ S ∧ (a,a) ∈ closure S ∧ ∀ z ∈ S, r z = 0 → j z = 0

theorem off_open (o : IsOpen T) (hr : Continuous r) (hj : ContinuousOn j {z ∈ T | r z = 0}) :
    IsOpen {z ∈ T | r z = 0 → j z = 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨m,e⟩
  by_cases k : r x = 0
  · have v := (hj x ⟨m,k⟩).eventually
      ((isOpen_discrete ({0} : Set ℤ)).mem_nhds (show j x ∈ ({0} : Set ℤ) from e k))
    rw [eventually_nhdsWithin_iff] at v
    filter_upwards [v,o.mem_nhds m] with y h t using ⟨t,fun l => h ⟨t,l⟩⟩
  filter_upwards [o.mem_nhds m,(isClosed_eq hr continuous_const).isOpen_compl.mem_nhds k]
    with y h t using ⟨h,fun l => (t l).elim⟩

theorem End.paths (e : End r j T p a) (o : IsOpen T) (hr : Continuous r)
    (hj : ContinuousOn j {z ∈ T | r z = 0}) :
    ∃ S, p ∈ S ∧ (a,a) ∈ closure S ∧ IsPathConnected S ∧
      S ⊆ {z ∈ T | r z = 0 → j z = 0} := by
  obtain ⟨A,s,c,hp,ha,h⟩ := e
  let U := {z ∈ T | r z = 0 → j z = 0}
  have sub : A ⊆ U := fun z m => ⟨s m,h z m⟩
  have kp := mem_connectedComponentIn (sub hp)
  exact ⟨connectedComponentIn U p,kp,
    closure_mono (c.subset_connectedComponentIn hp sub) ha,
    (off_open o hr hj).connectedComponentIn.isConnected_iff_isPathConnected.mp
      ⟨⟨p,kp⟩,isPreconnected_connectedComponentIn⟩,connectedComponentIn_subset U p⟩

def between (p q : Plane) (u : I) := p + u.val • (q - p)

theorem small_join {A B : Set Plane} (c : Continuous Q) (diag : ∀ x, Q (x,x) = 0)
    (ha : (a,a) ∈ closure A) (hb : (b,b) ∈ closure B) {d : ℝ} (hd : 0 < d) :
    ∃ p ∈ A, ∃ q ∈ B, ∀ t, Q (between p q t) < d := by
  let f := fun z : (Plane × Plane) × I => Q (between z.1.1 z.1.2 z.2)
  have cf : Continuous f := by unfold f between; fun_prop
  let k : Plane × Plane := ((a,a),(b,b))
  have sub : ({k} : Set (Plane × Plane)) ×ˢ (univ : Set I) ⊆ {z | f z < d} := by
    rintro ⟨x,t⟩ ⟨m,_⟩
    obtain rfl := mem_singleton_iff.mp m
    change Q (a+t.val*(b-a),a+t.val*(b-a)) < d
    rwa [diag]
  obtain ⟨U,V,op,_,hit,full,box⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_lt cf continuous_const) sub
  have m : k ∈ closure (A ×ˢ B) := by rw [closure_prod_eq]; exact ⟨ha,hb⟩
  obtain ⟨⟨x,y⟩,u,l,g⟩ := mem_closure_iff.mp m U op (hit (mem_singleton k))
  exact ⟨x,l,y,g,fun t => box (show ((x,y),t) ∈ U ×ˢ V from ⟨u,full (mem_univ _)⟩)⟩

theorem big_join (c : Continuous Q) (k : Convex ℝ T) (pos : ∀ z ∈ T, 0 < Q z)
    (hp : p ∈ T) (hq : q ∈ T) : ∃ e > 0, ∀ t, e ≤ Q (between p q t) := by
  have h : Continuous (fun t => Q (between p q t)) := by unfold between; fun_prop
  obtain ⟨t,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.continuousOn
  exact ⟨_,pos _ (k.add_smul_sub_mem hp hq t.property),fun u => lo (mem_univ u)⟩

end SquarePeg.Run
