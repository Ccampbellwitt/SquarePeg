import SquarePeg.JordanSide
import SquarePeg.SidePassage

/-! Localize the physical index to clopen parts of a common carrier.
Any given positively supported component meets all three sections.
No comparison of the three total masses is assumed. -/

noncomputable section
namespace SquarePeg.JordanCarrier
open Set LocalDegree TurningSectors DiagonalFibers AnglePassage
  FoldTransport ChartBundle PhysicalSideIndex JordanSide
open scoped unitInterval Classical

variable {γ : ℝ → ℂ} {D : ChartData γ} {w : JordanRows.Collar}
  {d : ℝ} {hd : 0 < d} {Y : Type*} [MetricSpace Y]

/-- The carrier coordinate need only be continuous on each of the
two root spaces. The same (B,c,t) always maps to the same point. -/
structure Data (D : ChartData γ) (w : JordanRows.Collar) {d : ℝ} (hd : 0 < d)
    (Y : Type*) [MetricSpace Y] where
  E : ℂ → ℝ → I → Prop
  tag : ℂ → ℝ → I → Y
  small : ∀ t, d < lengthAt w γ (low t)
  ci : IsClopen (inside D w hd E)
  ei : ∀ x ∈ inside D w hd E, x.val.2 ≠ 0 ∧ x.val.2 ≠ 1
  walls : ∀ x ∈ inside D w hd E, x.val.1.val.val.1 ≠ 0 ∧ x.val.1.val.val.1 ≠ 1
  co : IsClopen (outside D w E)
  eo : ∀ x ∈ outside D w E, x.val.2 ≠ 0 ∧ x.val.2 ≠ 1
  clear : w.ClearFor γ (w.chosen D (outside D w E))
  ti : Continuous (fun x : Zeros (H D w hd) =>
    tag (γ (prior w x.val.1.val.val)) (w.c x.val.1.val.val) x.val.2)
  toTag : Continuous (fun x : Zeros (w.marker D) =>
    tag x.val.1.val.1 x.val.1.val.2 x.val.2)

namespace Data
variable (T : Data D w hd Y)

def iTag (x : Zeros (H D w hd)) :=
  T.tag (γ (prior w x.val.1.val.val)) (w.c x.val.1.val.val) x.val.2

def oTag (x : Zeros (w.marker D)) :=
  T.tag x.val.1.val.1 x.val.1.val.2 x.val.2

def restrict (V : Set Y) (b : ℂ) (c : ℝ) (t : I) := T.E b c t ∧ T.tag b c t ∈ V

variable {V : Set Y}

theorem ic (v : IsClopen V) : IsClopen (inside D w hd (T.restrict V)) :=
  T.ci.inter (v.preimage T.ti)

theorem oc (v : IsClopen V) : IsClopen (outside D w (T.restrict V)) :=
  T.co.inter (v.preimage T.toTag)

theorem cleared (V : Set Y) : w.ClearFor γ (w.chosen D (outside D w (T.restrict V))) := by
  have sub : w.chosen D (outside D w (T.restrict V)) ⊆ w.chosen D (outside D w T.E) :=
    image_mono (fun _ h => h.1)
  exact ⟨fun z h => T.clear.offD z (sub h),fun z h => T.clear.offS z (sub h),
    fun t e h => T.clear.inS t e (sub h),fun t e h => T.clear.inD t e (sub h)⟩

def label (v : IsClopen V) : Label (inner D w hd) :=
  Label.marked (H_cont D w hd) (T.ic v) (fun z h => T.ei z h.1)
    (inner_walls D w hd _ (fun z h => T.walls z h.1))
    (inner_rim D w hd _ T.small)

def rows (v : IsClopen V) :=
  w.weights D (T.oc v) (fun z h => T.eo z h.1) (T.cleared V)

theorem compare (v : IsClopen V) :
    (T.label v).index = ((T.rows v).diagonal D).row ∧
    (T.label v).index = ((T.rows v).lateral D).row :=
  physical_compare D w hd _ T.small (T.ic v) (fun z h => T.ei z h.1)
    (fun z h => T.walls z h.1) (T.oc v) (fun z h => T.eo z h.1) (T.cleared V)

def weight : Weight Y ℤ where
  val V := if v : IsClopen V then (T.label v).index else 0
  empty := by
    rw [dif_pos isClopen_empty]
    apply Label.index_zero
    intro z _
    have e : inside D w hd (T.restrict ∅) = ∅ := eq_empty_of_forall_notMem fun _ h => h.2
    change mass (H_cont D w hd) z (inside D w hd (T.restrict ∅)) = 0
    rw [e,mass,preimage_empty]
    exact Weight.empty _
  add V W v u dis := by
    rw [dif_pos (v.union u),dif_pos v,dif_pos u]
    apply Label.index_add
    intro z
    have e : inside D w hd (T.restrict (V ∪ W)) =
        inside D w hd (T.restrict V) ∪ inside D w hd (T.restrict W) := by
      ext x
      exact and_or_left
    change mass (H_cont D w hd) z (inside D w hd (T.restrict (V ∪ W))) = _
    rw [e]
    exact mass_add _ _ _ _ (T.ic v) (T.ic u)
      (disjoint_left.mpr fun _ a b => disjoint_left.mp dis a.2 b.2)

theorem value (v : IsClopen V) : T.weight.val V = (T.label v).index := dif_pos v


def physical : Set Y :=
  T.iTag '' (inside D w hd T.E ∩
    {x | (inner D w hd).g x.val.1.val.val = 0})

def rowImage (B : Set (w.Keys γ)) : Set Y :=
  T.oTag '' (outside D w T.E ∩ {x | x.val.1 ∈ B})

def dk (z : Zeros (w.diag γ ∘ low)) := w.kd γ ⟨low z.val,z.property⟩
def sk (z : Zeros (w.side γ ∘ low)) := w.ks γ ⟨low z.val,z.property⟩

theorem physical_closed : IsClosed T.physical := by
  let P := inner D w hd
  haveI : CompactSpace (Zeros P.f) :=
    isCompact_iff_compactSpace.mp (isClosed_eq P.cf continuous_const).isCompact
  haveI : CompactSpace (Kept P) :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_const
      (P.cg.comp continuous_subtype_val)).isCompact
  haveI : CompactSpace (Zeros (H D w hd)) :=
    isCompact_iff_compactSpace.mp (isClosed_eq (H_cont D w hd) continuous_const).isCompact
  have cg : Continuous (fun x : Zeros (H D w hd) => P.g x.val.1.val.val) :=
    P.cg.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)))
  exact ((T.ci.isClosed.inter (isClosed_eq cg continuous_const)).isCompact.image T.ti).isClosed

theorem section_closed {B : Set (w.Keys γ)} (c : IsClosed B) : IsClosed (T.rowImage B) := by
  haveI : CompactSpace (Zeros (w.diag γ)) :=
    isCompact_iff_compactSpace.mp (isClosed_eq (w.cdiag D) continuous_const).isCompact
  haveI : CompactSpace (Zeros (w.side γ)) :=
    isCompact_iff_compactSpace.mp (isClosed_eq (w.cside D) continuous_const).isCompact
  haveI : CompactSpace (w.Keys γ) :=
    isCompact_iff_compactSpace.mp ((isCompact_range
      (continuous_subtype_val.comp (w.ckd D))).union
        (isCompact_range (continuous_subtype_val.comp (w.cks D))))
  haveI : CompactSpace (Zeros (w.marker D)) :=
    isCompact_iff_compactSpace.mp (isClosed_eq (w.marker_cont D) continuous_const).isCompact
  exact ((T.co.isClosed.inter (c.preimage
    (continuous_fst.comp continuous_subtype_val))).isCompact.image T.toTag).isClosed

theorem physical_hit {p : Y} (hp : PositiveAt T.weight p) :
    (connectedComponent p ∩ T.physical).Nonempty := by
  refine AnglePassage.meets hp T.physical_closed ?_
  intro V v dis
  rw [T.value v]
  apply le_of_eq
  apply Label.index_zero
  intro z hz
  have e : includeRoot (H D w hd) z ⁻¹' inside D w hd (T.restrict V) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact disjoint_left.mp dis hx.2
      ⟨includeRoot (H D w hd) z x,⟨hx.1,hz⟩,rfl⟩
  change mass (H_cont D w hd) z (inside D w hd (T.restrict V)) = 0
  rw [mass,e]
  exact Weight.empty _

theorem vanish {B : Set (w.Keys γ)} (v : IsClopen V) (dis : Disjoint V (T.rowImage B))
    (x : w.Keys γ) (hx : x ∈ B) : (T.rows v).m x = 0 := by
  by_contra nz
  obtain ⟨z,hz,rfl⟩ := (T.rows v).support _ nz
  exact disjoint_left.mp dis hz.2 ⟨z,⟨hz.1,hx⟩,rfl⟩

/-- The point p is fixed before either row is tested. -/
theorem same_component {p : Y} (hp : PositiveAt T.weight p) :
    (connectedComponent p ∩ T.physical).Nonempty ∧
    (connectedComponent p ∩ T.rowImage (range (dk (w := w) (γ := γ)))).Nonempty ∧
    (connectedComponent p ∩ T.rowImage (range (sk (w := w) (γ := γ)))).Nonempty := by
  refine ⟨T.physical_hit hp,?_,?_⟩
  · haveI : CompactSpace (Zeros (w.diag γ ∘ low)) :=
      isCompact_iff_compactSpace.mp (isClosed_eq ((w.cdiag D).comp low_cont)
        continuous_const).isCompact
    have c : Continuous (dk (w := w) (γ := γ)) :=
      (w.ckd D).comp ((low_cont.comp continuous_subtype_val).subtype_mk _)
    apply AnglePassage.meets hp (T.section_closed (isCompact_range c).isClosed)
    intro V v dis
    rw [T.value v,(T.compare v).1,SectionData.row]
    rw [degree_constant ((T.rows v).diagonal D).cf ((T.rows v).diagonal D).cj low_cont 0 (fun t e =>
      T.vanish v dis _ ⟨⟨t,e⟩,rfl⟩)]
    simp
  haveI : CompactSpace (Zeros (w.side γ ∘ low)) :=
    isCompact_iff_compactSpace.mp (isClosed_eq ((w.cside D).comp low_cont)
      continuous_const).isCompact
  have c : Continuous (sk (w := w) (γ := γ)) :=
    (w.cks D).comp ((low_cont.comp continuous_subtype_val).subtype_mk _)
  apply AnglePassage.meets hp (T.section_closed (isCompact_range c).isClosed)
  intro V v dis
  rw [T.value v,(T.compare v).2,SectionData.row]
  rw [degree_constant ((T.rows v).lateral D).cf ((T.rows v).lateral D).cj low_cont 0 (fun t e =>
    T.vanish v dis _ ⟨⟨t,e⟩,rfl⟩)]
  simp

end Data

/-- Use the actual (B,c,t) configuration space, with its subspace
topology. The default value is used only outside the selected roots. -/
abbrev Coordinates := (ℂ × ℝ) × I

variable (E : ℂ → ℝ → I → Prop) {S : Set Coordinates} (p : ↥S)

def point (b : ℂ) (c : ℝ) (t : I) : ↥S :=
  if h : E b c t ∧ ((b,c),t) ∈ S then ⟨_,h.2⟩ else p

theorem point_eq (z : Coordinates) (e : E z.1.1 z.1.2 z.2) (hz : z ∈ S) :
    (point E p z.1.1 z.1.2 z.2).val = z := by
  rw [point,dif_pos (And.intro e hz)]

theorem point_cont {X : Type*} [MetricSpace X] (u : X → Coordinates)
    (cu : Continuous u) (cl : IsClopen {x | E (u x).1.1 (u x).1.2 (u x).2})
    (sub : ∀ x, E (u x).1.1 (u x).1.2 (u x).2 → u x ∈ S) :
    Continuous (fun x => point E p (u x).1.1 (u x).1.2 (u x).2) := by
  let U := {x | E (u x).1.1 (u x).1.2 (u x).2}
  have c : Continuous (U.piecewise u (fun _ => p.val)) :=
    Continuous.piecewise (by simp [U,cl.frontier_eq]) cu continuous_const
  apply (continuous_induced_rng (f := fun v : ↥S => v.val)).2
  apply c.congr
  intro x
  change U.piecewise u (fun _ => p.val) x = (point E p (u x).1.1 (u x).1.2 (u x).2).val
  by_cases h : x ∈ U
  · rw [piecewise_eq_of_mem _ _ _ h]
    exact (point_eq E p (u x) h (sub x h)).symm
  rw [piecewise_eq_of_notMem _ _ _ h,point,dif_neg (fun a => h a.1)]

def rawInner (x : Zeros (H D w hd)) : Coordinates :=
  ((γ (prior w x.val.1.val.val),w.c x.val.1.val.val),x.val.2)

def rawOuter (x : Zeros (w.marker D)) : Coordinates :=
  (x.val.1.val,x.val.2)

theorem rawInner_cont : Continuous (rawInner (D := D) (w := w) (hd := hd)) := by
  have a := D.cont
  have b := w.cc
  have c := prior_cont w
  unfold rawInner
  fun_prop

theorem rawOuter_cont : Continuous (rawOuter (D := D) (w := w)) := by
  unfold rawOuter
  fun_prop

/-- S can be the union of the selected root images or a larger
prescribed carrier containing them. No quotienting of triangles. -/
def canonical (D : ChartData γ) (w : JordanRows.Collar) {d : ℝ} (hd : 0 < d)
    (small : ∀ t, d < lengthAt w γ (low t))
    (ci : IsClopen (inside D w hd E))
    (ei : ∀ x ∈ inside D w hd E, x.val.2 ≠ 0 ∧ x.val.2 ≠ 1)
    (walls : ∀ x ∈ inside D w hd E, x.val.1.val.val.1 ≠ 0 ∧ x.val.1.val.val.1 ≠ 1)
    (co : IsClopen (outside D w E))
    (eo : ∀ x ∈ outside D w E, x.val.2 ≠ 0 ∧ x.val.2 ≠ 1)
    (clear : w.ClearFor γ (w.chosen D (outside D w E)))
    (si : ∀ x ∈ inside D w hd E, rawInner x ∈ S)
    (so : ∀ x ∈ outside D w E, rawOuter x ∈ S) : Data D w hd ↥S where
  E := E
  tag := point E p
  small := small
  ci := ci
  ei := ei
  walls := walls
  co := co
  eo := eo
  clear := clear
  ti := point_cont E p rawInner rawInner_cont ci si
  toTag := point_cont E p rawOuter rawOuter_cont co so


/-- It suffices to identify the sum of finitely many collar weights
on clopen subsets of a neighborhood of the prescribed component.
Individual summands can be negative. -/
theorem local_cluster {ι : Type*} [Fintype ι] (original : Weight Y ℤ)
    (W : ι → Weight Y ℤ) {p : Y} (hp : PositiveAt original p)
    {N : Set Y} (op : IsOpen N) (cover : connectedComponent p ⊆ N)
    (localSum : ∀ V, IsClopen V → V ⊆ N → original.val V = ∑ i, (W i).val V) :
    ∃ i, PositiveAt (W i) p := by
  by_contra! no
  have bad (i : ι) : ∃ A : Set Y, IsOpen A ∧ connectedComponent p ⊆ A ∧
      ∀ V, IsClopen V → V ⊆ A → (W i).val V ≤ 0 := by
    have h := no i
    unfold PositiveAt at h
    push_neg at h
    exact h
  choose A a s nonpos using bad
  have all : connectedComponent p ⊆ ⋂ i, A i := subset_iInter s
  obtain ⟨V,v,b,pos⟩ := hp _ (op.inter (isOpen_iInter_of_finite a)) (subset_inter cover all)
  rw [localSum V v (b.trans inter_subset_left)] at pos
  exact (not_le_of_gt pos) (Finset.sum_nonpos fun i _ => nonpos i V v
    ((b.trans inter_subset_right).trans (iInter_subset A i)))

end SquarePeg.JordanCarrier
