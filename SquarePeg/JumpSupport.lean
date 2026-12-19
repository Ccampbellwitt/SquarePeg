import SquarePeg.JumpEssential

/-!
# Moving the two ends without moving the chosen component

The two ends may move in different preconnected regions. They can
pass through inactive zeros. For a supported component and any new
comparison, every clopen neighborhood carries a nonzero relative
index along that comparison.
-/
noncomputable section
namespace SquarePeg.LocalDegree.Test
open Set Real RelativePhase
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [NormalSpace X] [PreconnectedSpace X]
    {r : X → ℝ} (t : Test r)

def free (a b : X) : Prop :=
  ∃ S : Set X, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧ ∀ z : Zeros r, z.val ∈ S → t.j z = 0

theorem active {x : Zeros r} (h : x ∈ t.weight.support) : t.j x ≠ 0 := by
  intro e
  have c : IsClopen {z | t.j z = 0} :=
    ⟨isClosed_eq t.cj continuous_const, (isOpen_discrete {0}).preimage t.cj⟩
  obtain ⟨U,hu,s,m⟩ := h _ c e
  exact m (t.off hu isPreconnected_univ (mem_univ _) (mem_univ _) (fun _ _ hz => s hz))

theorem move {U : Set (Zeros r)} (c : IsClopen U) {a b : X}
    (h : t.free t.p a) (k : t.free t.q b) :
    t.weight.val U = (t.piece U c).index a b := by
  have eq (x y) (e : t.free x y) : (t.piece U c).value x = (t.piece U c).value y := by
    obtain ⟨S,hs,hx,hy,hz⟩ := e
    apply sub_eq_zero.mp
    apply Potential.index_zero (t.piece U c) t.cont hs hx hy
    intro z m
    rw [t.prescribed]
    by_cases v : z ∈ U
    · exact (indicator_of_mem v t.j).trans (hz _ m)
    exact indicator_of_notMem v t.j
  change t.count U = _
  rw [t.evaluate c _ (t.prescribed U c),Potential.index,eq _ _ h,eq _ _ k]
  rfl

theorem along {x : Zeros r} (h : x ∈ t.weight.support)
    {f : I → X} (c : Continuous f) (p : t.free t.p (f 0)) (q : t.free t.q (f 1))
    {U : Set (Zeros r)} (u : IsClopen U) (mem : x ∈ U) :
    ∃ w : I → ℝ, Continuous w ∧ w 0 = 0 ∧ w 1 = 0 ∧
      (∀ y, r (f y) = 0 → ∃ n : ℤ, w y = n) ∧
      (∀ y : Zeros (r ∘ f), (⟨f y,y.property⟩ : Zeros r) ∉ U → w y = 0) ∧
      Essential {0,1} (fun y => Circle.exp (2*π*SidePasting.takePos (r ∘ f) w y)) := by
  obtain ⟨V,v,s,n⟩ := h U u mem
  let L := (t.piece V v).pull f c
  have nonzero : L.index 0 1 ≠ 0 := by
    rw [t.move v p q] at n
    exact n
  have jump (y : Zeros (r ∘ f)) :
      L.jump y = V.indicator t.j ⟨f y,y.property⟩ := t.prescribed V v ⟨f y,y.property⟩
  have out (z : Zeros (r ∘ f)) (hz : z.val ∈ ({0,1} : Set I)) : L.jump z = 0 := by
    let b : Zeros r := ⟨f z,z.property⟩
    have e : t.j b = 0 := by
      rcases mem_insert_iff.mp hz with hz|hz
      · obtain ⟨S,_,_,m,e⟩ := p
        apply e
        change f z ∈ S
        rwa [hz]
      · obtain ⟨S,_,_,m,e⟩ := q
        apply e
        change f z ∈ S
        rwa [mem_singleton_iff.mp hz]
    rw [jump]
    by_cases h : b ∈ V
    · exact (indicator_of_mem h t.j).trans e
    exact indicator_of_notMem h t.j
  obtain ⟨w,cw,w0,w1,j,l⟩ := L.witness (t.cont.comp c) nonzero out
  refine ⟨w,cw,w0,w1,fun y hy => ⟨_,j ⟨y,hy⟩⟩,?_,l⟩
  intro y hy
  rw [j,jump,indicator_of_notMem (fun b => hy (s b)),Int.cast_zero]

end SquarePeg.LocalDegree.Test
