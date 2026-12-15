import SquarePeg.RootProjection

/-! Reverse crossings for families of scalar tests.

If the sign changes across the second parameter, a strict crossing in
the first parameter is stable on an open set. If no such crossing exists,
a whole slice vanishes at a limit of nonpositive, nonzero slices. -/

namespace SquarePeg.Exchange

open Set
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Without a strict reverse crossing, one common root is approached by
slices on which all values are nonpositive and some value is negative. -/
theorem common_root_closure [PreconnectedSpace Y] (G : X × Y → ℝ)
    (hc : Continuous G) (hn : ∃ x y, G (x,y) < 0) (hp : ∃ x y, 0 < G (x,y))
    (hno : ¬ ∃ y a b, G (a,y) < 0 ∧ 0 < G (b,y)) :
    ∃ y, (∀ x, G (x,y) = 0) ∧
      y ∈ closure {z | (∀ x, G (x,z) ≤ 0) ∧ ∃ x, G (x,z) < 0} := by
  let N : Set Y := {y | ∃ x, G (x,y) < 0}
  have hopen : IsOpen N := by
    have h : N = ⋃ x : X, {y | G (x,y) < 0} := by ext; simp [N]
    rw [h]
    exact isOpen_iUnion fun x => isOpen_lt
      (hc.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hle (z : Y) (hz : z ∈ N) (x : X) : G (x,z) ≤ 0 := by
    obtain ⟨a,ha⟩ := hz
    exact le_of_not_gt fun h => hno ⟨z,a,x,ha,h⟩
  have hbd : (frontier N).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    obtain ⟨a,u,hu⟩ := hn
    obtain ⟨b,v,hv⟩ := hp
    have hall := (isClopen_iff_frontier_eq_empty.mpr he).eq_univ ⟨u,a,hu⟩
    exact not_le.mpr hv (hle v (hall.symm ▸ mem_univ v) b)
  rw [hopen.frontier_eq] at hbd
  obtain ⟨y,hy,out⟩ := hbd
  refine ⟨y,fun x => le_antisymm ?_ (le_of_not_gt (fun h => out ⟨x,h⟩)), ?_⟩
  · have hclosed : IsClosed {z | G (x,z) ≤ 0} :=
      isClosed_le (hc.comp (continuous_const.prodMk continuous_id)) continuous_const
    exact closure_minimal (fun z hz => hle z hz x) hclosed hy
  · refine closure_mono ?_ hy
    exact fun z hz => ⟨hle z hz,hz⟩

/-- A strict forward sign change gives either common zeros with a one-sided
approach or a stable reverse crossing between the same two anchors. -/
theorem reverse_crossing [Nonempty X] [PreconnectedSpace Y]
    (G : X × Y → ℝ) (hc : Continuous G) (u v : Y)
    (hn : ∀ x, G (x,u) < 0) (hp : ∀ x, 0 < G (x,v)) :
    (∃ a b : X, ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, G (a,y) < 0 ∧ 0 < G (b,y)) ∨
    (∃ y, (∀ x, G (x,y) = 0) ∧
      y ∈ closure {z | (∀ x, G (x,z) ≤ 0) ∧ ∃ x, G (x,z) < 0}) := by
  by_cases h : ∃ y a b, G (a,y) < 0 ∧ 0 < G (b,y)
  · obtain ⟨y,a,b,ha,hb⟩ := h
    have hslice (x : X) : Continuous (fun z => G (x,z)) :=
      hc.comp (continuous_const.prodMk continuous_id)
    exact .inl ⟨a,b,{z | G (a,z) < 0} ∩ {z | 0 < G (b,z)},
      (isOpen_lt (hslice a) continuous_const).inter (isOpen_lt continuous_const (hslice b)),
      ⟨y,ha,hb⟩,fun _ hz => hz⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact .inr (common_root_closure G hc ⟨x,u,hn x⟩ ⟨x,v,hp x⟩ h)

/-- In a first-countable parameter space the approaching slices can be
chosen as a sequence of parameters distinct from the universal root. -/
theorem common_root_sequence [PreconnectedSpace Y] [FirstCountableTopology Y]
    (G : X × Y → ℝ) (hc : Continuous G) (hn : ∃ x y, G (x,y) < 0)
    (hp : ∃ x y, 0 < G (x,y)) (hno : ¬ ∃ y a b, G (a,y) < 0 ∧ 0 < G (b,y)) :
    ∃ y, (∀ x, G (x,y) = 0) ∧ ∃ z : ℕ → Y, Filter.Tendsto z Filter.atTop (nhds y) ∧
      ∀ n, z n ≠ y ∧ (∀ x, G (x,z n) ≤ 0) ∧ ∃ x, G (x,z n) < 0 := by
  obtain ⟨y,hy,h⟩ := common_root_closure G hc hn hp hno
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h
  refine ⟨y,hy,z,ht,fun n => ⟨?_,hz n⟩⟩
  intro he
  obtain ⟨x,hx⟩ := (hz n).2
  rw [he,hy] at hx
  exact lt_irrefl _ hx

/-- The reverse crossing supplies a compact connected zero family over
each compact connected parameter space mapping into its open set. -/
theorem reverse_root_projection [PathConnectedSpace X]
    {T : Type*} [MetricSpace T] [CompactSpace T] [ConnectedSpace T]
    (G : X × Y → ℝ) (hc : Continuous G) (a b : X) (w : T → Y) (hw : Continuous w)
    (h : ∀ t, G (a,w t) < 0 ∧ 0 < G (b,w t)) :
    ∃ S : Set (X × Y), IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, G p = 0) ∧ Prod.snd '' S = range w := by
  let q := (PathConnectedSpace.joined a b).somePath
  let P := fun p : T × I => (q p.2, w p.1)
  have hP : Continuous P := (q.continuous.comp continuous_snd).prodMk (hw.comp continuous_fst)
  obtain ⟨C,hcpt,hconn,hzero,hall⟩ := root_projection (G ∘ P) (hc.comp hP)
    (fun t => by simpa [P] using (h t).1.le)
    (fun t => by simpa [P] using (h t).2.le)
  refine ⟨P '' C,hcpt.image hP,hconn.image P hP.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hzero p hp
  · ext y
    constructor
    · rintro ⟨_,⟨p,_,rfl⟩,rfl⟩
      exact ⟨p.1,rfl⟩
    · rintro ⟨t,rfl⟩
      obtain ⟨s,hs⟩ := hall t
      exact ⟨P (t,s),⟨(t,s),hs,rfl⟩,rfl⟩

end SquarePeg.Exchange
