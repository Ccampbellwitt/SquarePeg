import SquarePeg.RootProjection

/-! Short contacts on either side of a negative excursion. -/

namespace SquarePeg.Exchange
open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]

private theorem pair_of_signs (f : X × ℝ → ℝ) (hf : Continuous f)
    {u U : ℝ} (hu : 0 < u) (hU : u < U)
    (left : ∀ x, 0 < f (x,0)) (mid : ∀ x, f (x,u) < 0) (right : ∀ x, 0 < f (x,U)) :
    ∃ S : Set (X × ℝ × ℝ), IsCompact S ∧ IsConnected S ∧
      (∀ x, ∃ a b, (x,a,b) ∈ S) ∧
      ∀ p ∈ S, p.2.1 ∈ Ioo 0 u ∧ p.2.2 ∈ Ioo u U ∧
        f (p.1,p.2.1) = 0 ∧ f (p.1,p.2.2) = 0 := by
  let L := Icc 0 u
  let R := Icc u U
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp (isConnected_Icc hu.le)
  letI : ConnectedSpace R := isConnected_iff_connectedSpace.mp (isConnected_Icc hU.le)
  letI : CompactSpace L := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace R := isCompact_iff_compactSpace.mp isCompact_Icc
  let g := fun p : X × L => f (p.1,p.2.val)
  have hg : Continuous g := hf.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨A,hA,cA,zA,prA⟩ := continuum_projection g hg
    ⟨u,hu.le,le_rfl⟩ ⟨0,le_rfl,hu.le⟩ mid left
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  letI : ConnectedSpace A := isConnected_iff_connectedSpace.mp cA
  let k := fun p : A × R => f (p.1.val.1,p.2.val)
  have hk : Continuous k := by unfold k; fun_prop
  obtain ⟨B,hB,cB,zB,prB⟩ := continuum_projection k hk
    ⟨u,le_rfl,hU.le⟩ ⟨U,hU.le,le_rfl⟩ (fun p => mid p.val.1) (fun p => right p.val.1)
  let q := fun p : A × R => (p.1.val.1,p.1.val.2.val,p.2.val)
  have hq : Continuous q := by unfold q; fun_prop
  refine ⟨q '' B,hB.image hq,cB.image q hq.continuousOn,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := prA x
    obtain ⟨b,hb⟩ := prB ⟨(x,a),ha⟩
    exact ⟨a.val,b.val,_,hb,rfl⟩
  · rintro _ ⟨⟨⟨⟨x,a⟩,ha⟩,b⟩,hb,rfl⟩
    have ea : f (x,a.val) = 0 := zA _ ha
    have eb : f (x,b.val) = 0 := zB _ hb
    refine ⟨⟨a.property.1.lt_of_ne ?_,a.property.2.lt_of_ne ?_⟩,
      ⟨b.property.1.lt_of_ne ?_,b.property.2.lt_of_ne ?_⟩,ea,eb⟩
    · intro h
      rw [← h] at ea
      exact (left x).ne ea.symm
    · intro h
      rw [h] at ea
      exact (mid x).ne ea
    · intro h
      rw [← h] at eb
      exact (mid x).ne eb
    · intro h
      rw [h] at eb
      exact (right x).ne eb.symm

/-- The witness at u separates two short contacts for every anchor in
a connected set within distance b of the original anchor F p. The
residual can evaluate either of the two diagonal completion formulas. -/
theorem excursion_pair (E : ℝ → ℂ) (F : X → ℂ) (R : ℂ × ℂ → ℝ)
    (he : Continuous E) (hf : Continuous F) (hr : Continuous R)
    {r s b h u U : ℝ} (hu : 0 < u) (hU : u < U)
    (hp : h + b < r - s) (hs : h + b < s)
    (p : X) (e0 : E 0 = 0) (eU : ‖E U‖ = r)
    (fp : ‖F p‖ = s) (fb : ∀ x, ‖F x‖ ≤ s) (near : ∀ x, dist (F x) (F p) ≤ b)
    (far : r - s ≤ dist (E u) (F p))
    (left : 0 ≤ R (E 0,F p)) (right : 0 ≤ R (E U,F p))
    (negative : R (E u,F p) < 0)
    (short : ∀ x t, t ∈ Icc 0 U → R (E t,F x) = 0 → dist (E t) (F x) < h) :
    ∃ S : Set (X × ℝ × ℝ), IsCompact S ∧ IsConnected S ∧
      (∀ x, ∃ a b, (x,a,b) ∈ S) ∧
      ∀ z ∈ S, z.2.1 ∈ Ioo 0 u ∧ z.2.2 ∈ Ioo u U ∧
        R (E z.2.1,F z.1) = 0 ∧ R (E z.2.2,F z.1) = 0 ∧
        dist (E z.2.1) (F z.1) < h ∧ dist (E z.2.2) (F z.1) < h := by
  have positive (t : ℝ) (ht : t ∈ Icc 0 U) (h0 : 0 ≤ R (E t,F p))
      (bound : ∀ y, h ≤ dist (E t) (F y)) (x : X) : 0 < R (E t,F x) := by
    apply lt_of_not_ge
    intro eq
    have hc : Continuous (fun y => R (E t,F y)) := hr.comp (continuous_const.prodMk hf)
    obtain ⟨y,hy⟩ := intermediate_value_univ x p hc
      (show (0 : ℝ) ∈ Icc (R (E t,F x)) (R (E t,F p)) from ⟨eq,h0⟩)
    exact not_le_of_gt (short y t ht hy) (bound y)
  have l : ∀ x, 0 < R (E 0,F x) := by
    apply positive 0 ⟨le_rfl,hu.le.trans hU.le⟩ left
    intro x
    apply le_of_not_gt
    intro a
    rw [e0,dist_zero_left] at a
    have c := dist_triangle (0 : ℂ) (F x) (F p)
    rw [dist_zero_left,dist_zero_left] at c
    linarith [near x]
  have m (x : X) : R (E u,F x) < 0 := by
    apply lt_of_not_ge
    intro eq
    have hc : Continuous (fun y => R (E u,F y)) := hr.comp (continuous_const.prodMk hf)
    obtain ⟨y,hy⟩ := intermediate_value_univ p x hc
      (show (0 : ℝ) ∈ Icc (R (E u,F p)) (R (E u,F x)) from ⟨negative.le,eq⟩)
    have a := short y u ⟨hu.le,hU.le⟩ hy
    linarith [dist_triangle (E u) (F y) (F p),near y]
  have rgt : ∀ x, 0 < R (E U,F x) := by
    apply positive U ⟨hu.le.trans hU.le,le_rfl⟩ right
    intro x
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le (E U) (F x),fb x,dist_nonneg (x := F x) (y := F p),near x]
  have hc : Continuous (fun z : X × ℝ => R (E z.2,F z.1)) :=
    hr.comp ((he.comp continuous_snd).prodMk (hf.comp continuous_fst))
  obtain ⟨S,c,k,proj,roots⟩ := pair_of_signs _ hc hu hU l m rgt
  refine ⟨S,c,k,proj,?_⟩
  intro z hz
  obtain ⟨a,d,e,f⟩ := roots z hz
  exact ⟨a,d,e,f,short _ _ ⟨a.1.le,a.2.le.trans hU.le⟩ e,
    short _ _ ⟨hu.le.trans d.1.le,d.2.le⟩ f⟩

end SquarePeg.Exchange
