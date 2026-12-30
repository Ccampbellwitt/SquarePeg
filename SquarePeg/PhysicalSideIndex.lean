import SquarePeg.CommonSection

/-! A scalar index for a physical cutoff. Here the second coordinate
increases from a gap strictly below the cutoff to the common gap row.
Only the retained side of the physical cutoff carries multiplicities. -/

noncomputable section
namespace SquarePeg.PhysicalSideIndex
open Set LocalDegree TurningSectors FoldTransport
open scoped unitInterval

/-- In the diagonal chart f is the inside-positive residual and g is
the physical side minus its initial level. No graph condition on g. -/
structure Collar where
  f : Window → ℝ
  g : Window → ℝ
  cf : Continuous f
  cg : Continuous g
  bottom : ∀ z : Zeros f, z.val.2 = 0 → g z.val < 0

abbrev Kept (D : Collar) := {z : Zeros D.f // 0 ≤ D.g z.val}

structure Label (D : Collar) where
  m : Kept D → ℤ
  cm : Continuous m
  walls : ∀ z : Kept D, z.val.val.1 = 0 ∨ z.val.val.1 = 1 → m z = 0
  rim : ∀ z : Kept D, z.val.val.2 = 1 → D.g z.val.val = 0 → m z = 0

private theorem paste {X : Type*} [MetricSpace X] {g : X → ℝ} (cg : Continuous g)
    {a : X → ℤ} (ca : ContinuousOn a {x | 0 ≤ g x})
    (off : ∀ x, g x < 0 → a x = 0) (edge : ∀ x, g x = 0 → a x = 0) :
    Continuous a := by
  have c : Continuous (fun x => if 0 ≤ g x then a x else (0 : ℤ)) :=
    continuous_if_le continuous_const cg ca continuousOn_const
      (fun x h => edge x h.symm)
  apply c.congr
  intro x
  split
  · rfl
  next h => exact (off x (lt_of_not_ge h)).symm

namespace Label
variable {D : Collar} (L M N : Label D)

/-- The zero extension can jump at the physical level. -/
def read (z : Zeros D.f) : ℤ :=
  if h : 0 ≤ D.g z.val then L.m ⟨z,h⟩ else 0

theorem read_on : ContinuousOn L.read {z | 0 ≤ D.g z.val} := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply L.cm.congr
  intro z
  change L.m z = L.read z.val
  rw [read,dif_pos z.property]

def top (D : Collar) (z : Zeros (D.f ∘ low)) : Zeros D.f := ⟨low z.val,z.property⟩

theorem trace_cont : Continuous (L.read ∘ top D) := by
  have c : Continuous (top D) :=
    (low_cont.comp continuous_subtype_val).subtype_mk _
  apply paste (g := fun z => D.g (top D z).val)
    (D.cg.comp (continuous_subtype_val.comp c))
    (L.read_on.comp c.continuousOn (fun _ h => h))
  · intro z h
    change L.read (top D z) = 0
    rw [read,dif_neg (not_le.mpr h)]
  intro z h
  change L.read (top D z) = 0
  rw [read,dif_pos h.ge]
  exact L.rim _ rfl h

def rowTest : Test (D.f ∘ low) where
  cont := D.cf.comp low_cont
  lifts := convex_liftable (convex_Icc (0:ℝ) 1) 0
  j := L.read ∘ top D
  cj := L.trace_cont
  p := 0
  q := 1

/-- The other three edges have zero retained jump. The sign takes the
top in increasing first coordinate, opposite its boundary orientation. -/
def index : ℤ := L.rowTest.weight.val univ

/-- The scalar physical index uses only the trace on the common row.
The two rectangles need not have the same residual away from the row. -/
theorem index_eq_row (E : SectionData)
    (same : ∀ t, E.f (low t) = D.f (low t))
    (labels : ∀ t, ∀ e : E.f (low t) = 0, ∀ d : D.f (low t) = 0,
      E.j ⟨low t,e⟩ = L.read ⟨low t,d⟩) :
    L.index = E.row := by
  let p : Zeros (D.f ∘ low) → Zeros (E.f ∘ low) :=
    fun z => ⟨z.val,(same z.val).trans z.property⟩
  have cp : Continuous p := continuous_subtype_val.subtype_mk _
  have h := L.rowTest.compatible (test E.cf E.cj low_cont) id continuous_id
    same rfl rfl p cp (fun _ => rfl) (fun z => labels z.val (p z).property z.property)
    univ isClopen_univ
  rw [preimage_univ] at h
  exact h.symm

/-- Tightening the physical cutoff does not alter the scalar index when
the discarded portion of the common row has zero selected charge. This
compares two cutoffs, not a homotopy of the physical slice. -/
theorem index_recut {E : Collar} (M' : Label E)
    (same : ∀ z, E.f z = D.f z)
    (tight : ∀ z, E.g z ≤ D.g z)
    (kept_agree : ∀ z : Kept E, M'.m z =
      L.m ⟨⟨z.val.val,(same z.val.val).symm.trans z.val.property⟩,
        z.property.trans (tight z.val.val)⟩)
    (clear : ∀ (t : I) (e : D.f (low t) = 0) (h : 0 ≤ D.g (low t)),
      E.g (low t) < 0 → L.m ⟨⟨low t,e⟩,h⟩ = 0) :
    L.index = M'.index := by
  let p : Zeros (D.f ∘ low) → Zeros (E.f ∘ low) :=
    fun z => ⟨z.val,(same (low z.val)).trans z.property⟩
  have cp : Continuous p := continuous_subtype_val.subtype_mk _
  have labels (z : Zeros (D.f ∘ low)) : M'.rowTest.j (p z) = L.rowTest.j z := by
    change M'.read ⟨low z.val,(p z).property⟩ = L.read ⟨low z.val,z.property⟩
    unfold read
    by_cases h : 0 ≤ E.g (low z.val)
    · have h' : 0 ≤ D.g (low z.val) := h.trans (tight _)
      rw [dif_pos h,dif_pos h']
      exact kept_agree ⟨⟨low z.val,(p z).property⟩,h⟩
    · rw [dif_neg h]
      by_cases h' : 0 ≤ D.g (low z.val)
      · rw [dif_pos h',clear _ _ h' (lt_of_not_ge h)]
      · rw [dif_neg h']
  have eq := L.rowTest.compatible M'.rowTest id continuous_id
    (fun t => same (low t)) rfl rfl p cp (fun _ => rfl) labels univ isClopen_univ
  rw [preimage_univ] at eq
  exact eq.symm

private theorem boundary_zero (P : Potential D.f)
    (bot : ∀ z : Zeros D.f, z.val.2 = 0 → P.jump z = 0)
    (walls : ∀ z : Zeros D.f, z.val.1 = 0 ∨ z.val.1 = 1 → P.jump z = 0) :
    P.index (0,1) (1,1) = 0 := by
  have b : P.index (0,0) (1,0) = 0 :=
    P.index_zero D.cf (isPreconnected_range (continuous_id.prodMk continuous_const :
      Continuous (fun t : I => (t,(0:I))))) ⟨0,rfl⟩ ⟨1,rfl⟩
      (fun z hz => bot z (by obtain ⟨t,ht⟩ := hz; exact congrArg Prod.snd ht.symm))
  have w (x : I) (hx : x = 0 ∨ x = 1) : P.index (x,0) (x,1) = 0 := by
    apply P.index_zero D.cf (isPreconnected_range (fiber_cont x)) ⟨0,rfl⟩ ⟨1,rfl⟩
    intro z hz
    obtain ⟨t,ht⟩ := hz
    have eq : z.val.1 = x := congrArg Prod.fst ht.symm
    exact walls z (by rw [eq]; exact hx)
  have l := w 0 (.inl rfl)
  have r := w 1 (.inr rfl)
  unfold Potential.index at b l r ⊢
  omega

/-- Equality is required only at the physical joint zeros. The two
selections can differ throughout the open retained region. -/
theorem index_congr (agree : ∀ z : Kept D, D.g z.val.val = 0 → L.m z = M.m z) :
    L.index = M.index := by
  let j := fun z : Zeros D.f => L.read z - M.read z
  have cj : Continuous j := by
    apply paste (g := fun z : Zeros D.f => D.g z.val)
      (D.cg.comp continuous_subtype_val) (L.read_on.sub M.read_on)
    · intro z h
      change D.g z.val < 0 at h
      simp only [read,dif_neg (not_le.mpr h),sub_self]
    intro z h
    change D.g z.val = 0 at h
    rw [read,read,dif_pos h.ge,dif_pos h.ge,agree ⟨z,h.ge⟩ h,sub_self]
  have bot (z : Zeros D.f) (hz : z.val.2 = 0) : j z = 0 := by
    simp only [j,read,dif_neg (not_le.mpr (D.bottom z hz)),sub_self]
  obtain ⟨P,e⟩ := cylinder D.cf cj bot
  have zero : P.index (0,1) (1,1) = 0 := by
    apply boundary_zero (D := D) P (fun z hz => (e z).trans (bot z hz))
    intro z hz
    rw [e]
    unfold j read
    by_cases h : 0 ≤ D.g z.val
    · rw [dif_pos h,dif_pos h,L.walls ⟨z,h⟩ hz,M.walls ⟨z,h⟩ hz,sub_self]
    rw [dif_neg h,dif_neg h,sub_self]
  obtain ⟨Q,q⟩ := M.rowTest.lifts.realize M.rowTest.cont M.rowTest.cj
  let R := P.pull low low_cont
  have add (z : Zeros (D.f ∘ low)) : (R.add Q).jump z = L.rowTest.j z := by
    have a : R.jump z = L.rowTest.j z - M.rowTest.j z := e (top D z)
    have b := q z
    simp only [Potential.jump,Potential.add] at a b ⊢
    omega
  have r : R.index 0 1 = 0 := zero
  unfold index
  rw [L.rowTest.total _ add,M.rowTest.total Q q,Potential.index_add]
  change R.index 0 1 + Q.index 0 1 = Q.index 0 1
  rw [r,zero_add]

/-- Additivity for signed multiplicities, including negative weights. -/
theorem index_add (sum : ∀ z : Kept D, N.m z = L.m z + M.m z) :
    N.index = L.index + M.index := by
  obtain ⟨P,p⟩ := L.rowTest.lifts.realize L.rowTest.cont L.rowTest.cj
  obtain ⟨Q,q⟩ := M.rowTest.lifts.realize M.rowTest.cont M.rowTest.cj
  have add (z : Zeros (D.f ∘ low)) : (P.add Q).jump z = N.rowTest.j z := by
    have e : (P.add Q).jump z = P.jump z + Q.jump z := by
      simp only [Potential.jump,Potential.add]
      omega
    rw [e,p,q]
    change L.read (top D z) + M.read (top D z) = N.read (top D z)
    by_cases h : 0 ≤ D.g (top D z).val
    · simp only [read,dif_pos h,sum]
    simp only [read,dif_neg h,zero_add]
  unfold index
  rw [N.rowTest.total _ add,L.rowTest.total P p,M.rowTest.total Q q,Potential.index_add]
  rfl

theorem index_zero (empty : ∀ z : Kept D, D.g z.val.val = 0 → L.m z = 0) :
    L.index = 0 := by
  let O : Label D := ⟨fun _ => 0,continuous_const,fun _ _ => rfl,fun _ _ _ => rfl⟩
  have e := L.index_congr O (fun z h => empty z h)
  have a := O.index_add O O (fun _ => by change (0:ℤ) = 0 + 0; norm_num)
  omega

/-- A signed label from the actual clopen marked fibers over the retained
base. The edge conditions concern masses, so cancellation is allowed. -/
def marked {H : Kept D × I → ℝ} (ch : Continuous H) {U : Set (Zeros H)}
    (cl : IsClopen U) (ends : ∀ z ∈ U, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1)
    (walls : ∀ z : Kept D, z.val.val.1 = 0 ∨ z.val.val.1 = 1 →
      DiagonalFibers.mass ch z U = 0)
    (rim : ∀ z : Kept D, z.val.val.2 = 1 → D.g z.val.val = 0 →
      DiagonalFibers.mass ch z U = 0) : Label D where
  m z := DiagonalFibers.mass ch z U
  cm := (marked_degree ch cl ends).congr fun z => (DiagonalFibers.mass_eq ch z cl).symm
  walls := walls
  rim := rim

/-- Agreement of the marked selections themselves is needed only at
zeros over the original physical slice. -/
theorem marked_congr {H : Kept D × I → ℝ} (ch : Continuous H)
    (U V : Set (Zeros H))
    (u : ∀ z, L.m z = DiagonalFibers.mass ch z U)
    (v : ∀ z, M.m z = DiagonalFibers.mass ch z V)
    (same : ∀ z : Zeros H, D.g z.val.1.val.val = 0 → (z ∈ U ↔ z ∈ V)) :
    L.index = M.index := by
  apply L.index_congr M
  intro z hz
  have eq : DiagonalFibers.includeRoot H z ⁻¹' U =
      DiagonalFibers.includeRoot H z ⁻¹' V := by
    ext x
    exact same (DiagonalFibers.includeRoot H z x) hz
  rw [u,v]
  unfold DiagonalFibers.mass
  rw [eq]

end Label
end SquarePeg.PhysicalSideIndex
