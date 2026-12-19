import SquarePeg.RunDiagonal

/-!
# Extracting exterior ends from connected witnesses

Every small witness reaches the same positive cut inside its open
sector component. Compactness on the cut yields a component carrying
a subsequence all the way to collapse. The original set need not
have a connected tail and its closure at collapse is never used
to join two genuine points.
-/
namespace SquarePeg.SidePasting
open Set Filter Topology

variable {U S : Set Plane} {f : Plane → ℝ} {b : ℝ} {p q : Plane}

theorem cut_component (o : IsOpen U) (cf : Continuous f)
    (conn : IsPreconnected S) (sub : ∀ z ∈ S, f z ≤ b → z ∈ U)
    (hp : p ∈ S) (lp : f p < b) (hq : q ∈ S) (uq : b < f q) :
    ∃ z ∈ S, f z = b ∧ z ∈ connectedComponentIn U p := by
  let C := connectedComponentIn U p
  let A := C ∩ {z | f z < b}
  let B := (U \ C) ∪ {z | b < f z}
  have ca : IsOpen A := o.connectedComponentIn.inter (isOpen_lt cf continuous_const)
  have cb : IsOpen B := by
    apply IsOpen.union _ (isOpen_lt continuous_const cf)
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨h,m⟩
    refine ⟨connectedComponentIn U z,?_,o.connectedComponentIn,mem_connectedComponentIn h⟩
    intro y hy
    refine ⟨connectedComponentIn_subset _ _ hy,fun e => m ?_⟩
    unfold C at *
    rw [connectedComponentIn_eq e,← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn h
  have dis : Disjoint A B :=
    disjoint_left.mpr fun z hz h => h.elim (fun l => l.2 hz.1) (fun r =>
      (not_lt.mpr (show f z < b from hz.2).le) r)
  by_contra! h
  have cover : S ⊆ A ∪ B := by
    intro z hz
    rcases lt_trichotomy (f z) b with l|e|r
    · by_cases t : z ∈ C
      · exact .inl ⟨t,l⟩
      exact .inr (.inl ⟨sub z hz l.le,t⟩)
    · exact .inr (.inl ⟨sub z hz e.le,h z hz e⟩)
    exact .inr (.inr r)
  have a : S ⊆ A := conn.subset_left_of_subset_union ca cb dis cover
    ⟨p,hp,mem_connectedComponentIn (sub p hp lp.le),lp⟩
  exact (not_lt.mpr uq.le) (a hq).2

/-- Only the witnesses on the positive cut need a compact bound. -/
theorem anchor {K : Set Plane} (o : IsOpen U) (ck : IsCompact K) (ku : K ⊆ U)
    {z : ℕ → Plane} {x : Plane} (lim : Tendsto z atTop (𝓝 x))
    (hit : ∀ᶠ n in atTop, (K ∩ connectedComponentIn U (z n)).Nonempty) :
    ∃ V ⊆ U, IsPreconnected V ∧ x ∈ closure V ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop, z (φ n) ∈ V := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hit
  choose y hy using fun n => hN (n+N) (Nat.le_add_left N n)
  obtain ⟨a,ha,ψ,inc,l⟩ := ck.tendsto_subseq (fun n => (hy n).1)
  let V := connectedComponentIn U a
  let φ := fun n => ψ n + N
  have mono : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (inc h) N
  have mem : ∀ᶠ n in atTop, z (φ n) ∈ V := by
    filter_upwards [l.eventually (o.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn (ku ha)))] with n h
    change y (ψ n) ∈ connectedComponentIn U a at h
    unfold V
    rw [connectedComponentIn_eq h,← connectedComponentIn_eq (hy (ψ n)).2]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,(hy (ψ n)).2⟩)
  exact ⟨V,connectedComponentIn_subset _ _,isPreconnected_connectedComponentIn,
    isClosed_closure.mem_of_tendsto (lim.comp mono.tendsto_atTop)
      (mem.mono fun _ h => subset_closure h),φ,mono,mem⟩

end SquarePeg.SidePasting
