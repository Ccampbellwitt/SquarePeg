import SquarePeg.GridCube
import SquarePeg.ArcSeparation

/-! Separating the end faces on a compact zero set. -/

namespace SquarePeg.Grid
open Set
open scoped unitInterval

/-- A preconnected subset of the zero locus meeting two specified slices. -/
def Spans (G : Cube → ℂ) (a b : I) : Prop :=
  ∃ S : Set Cube, IsPreconnected S ∧ (∀ x ∈ S, G x = 0) ∧
    (∃ x ∈ S, x.1 = a) ∧ ∃ x ∈ S, x.1 = b

/-- If no zero component spans the cube, separate the faces on the zero
locus and extend its locally constant sign to the cube. -/
theorem grid_separation {G : Cube → ℂ} (hG : Continuous G) (hn : ¬ Spans G 0 1) :
    ∃ h : Cube → ℝ, Continuous h ∧ ∀ x, G x = 0 →
      h x ≠ 0 ∧ (x.1 = 0 → h x < 0) ∧ (x.1 = 1 → 0 < h x) := by
  classical
  let Z : Set Cube := {x | G x = 0}
  have hz : IsClosed Z := isClosed_eq hG continuous_const
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz.isCompact
  let L : Set Z := {x | x.val.1 = 0}
  let R : Set Z := {x | x.val.1 = 1}
  have hL : IsClosed L := isClosed_eq continuous_subtype_val.fst continuous_const
  have hR : IsClosed R := isClosed_eq continuous_subtype_val.fst continuous_const
  obtain ⟨V,hV,hl,hr⟩ := (OuterArc.clopen_separation_iff hL hR).mpr (by
    intro x hx
    refine disjoint_left.mpr ?_
    intro y hy hr
    apply hn
    refine ⟨Subtype.val '' connectedComponent x,
      isConnected_connectedComponent.isPreconnected.image _ continuous_subtype_val.continuousOn,
      ?_, ⟨x.val, ⟨x, mem_connectedComponent, rfl⟩, hx⟩, ⟨y.val, ⟨y, hy, rfl⟩, hr⟩⟩
    rintro _ ⟨z, _, rfl⟩
    exact z.property)
  let f := V.piecewise (fun _ => (-1 : ℝ)) (fun _ => 1)
  have hf : Continuous f :=
    Continuous.piecewise (by simp [hV.frontier_eq]) continuous_const continuous_const
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hz (⟨f,hf⟩ : C(Z,ℝ))
  refine ⟨g, g.continuous, ?_⟩
  intro x hx
  let z : Z := ⟨x,hx⟩
  have he : g x = f z := DFunLike.congr_fun hg z
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hv : z ∈ V <;> simp [f, piecewise, hv]
  · intro h
    have hv : z ∈ V := hl h
    simp [f, piecewise, hv]
  · intro h
    have hv : z ∉ V := fun hv => disjoint_left.mp hr hv h
    simp [f, piecewise, hv]

/-- Interior crossings at arbitrarily wide intervals suffice. Closed
projections give two interior slices with opposite forced signs. -/
theorem spans_of_interior {G : Cube → ℂ} (hG : Continuous G)
    (hs : ∀ a b : I, 0 < a → a < b → b < 1 → Spans G a b) : Spans G 0 1 := by
  classical
  by_contra hn
  obtain ⟨h,hc,he⟩ := grid_separation hG hn
  let A := {x : Cube | G x = 0} ∩ {x | 0 ≤ h x}
  let B := {x : Cube | G x = 0} ∩ {x | h x ≤ 0}
  have hz := isClosed_eq hG (continuous_const (y := (0 : ℂ)))
  have ha : IsClosed (Prod.fst '' A) :=
    ((hz.inter (isClosed_le continuous_const hc)).isCompact.image continuous_fst).isClosed
  have hb : IsClosed (Prod.fst '' B) :=
    ((hz.inter (isClosed_le hc continuous_const)).isCompact.image continuous_fst).isClosed
  obtain ⟨m,hm,hm'⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  obtain ⟨a,⟨ha0,ham⟩,ha'⟩ : ∃ a ∈ Ioo 0 m, a ∉ Prod.fst '' A := by
    by_contra! hall
    have hsub := closure_minimal (show Ioo 0 m ⊆ Prod.fst '' A from fun a => hall a) ha
    rw [closure_Ioo hm.ne] at hsub
    obtain ⟨x,hx,hx0⟩ := hsub (left_mem_Icc.mpr hm.le)
    exact not_le.mpr ((he x hx.1).2.1 hx0) hx.2
  obtain ⟨b,⟨hmb,hb1⟩,hb'⟩ : ∃ b ∈ Ioo m 1, b ∉ Prod.fst '' B := by
    by_contra! hall
    have hsub := closure_minimal (show Ioo m 1 ⊆ Prod.fst '' B from fun b => hall b) hb
    rw [closure_Ioo hm'.ne] at hsub
    obtain ⟨x,hx,hx1⟩ := hsub (right_mem_Icc.mpr hm'.le)
    exact not_le.mpr ((he x hx.1).2.2 hx1) hx.2
  obtain ⟨S,hS,hzS,⟨x,hx,hxa⟩,y,hy,hyb⟩ := hs a b ha0 (ham.trans hmb) hb1
  have hneg : h x < 0 := lt_of_not_ge fun hu => ha' ⟨x, ⟨hzS x hx, hu⟩, hxa⟩
  have hpos : 0 < h y := lt_of_not_ge fun hu => hb' ⟨y, ⟨hzS y hy, hu⟩, hyb⟩
  obtain ⟨z,hzS',hz0⟩ := hS.intermediate_value hx hy hc.continuousOn
    (show (0 : ℝ) ∈ Icc (h x) (h y) from ⟨hneg.le, hpos.le⟩)
  exact (he z (hzS z hzS')).1 hz0

end SquarePeg.Grid
