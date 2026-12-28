import SquarePeg.PairedDepthsStationaryProjection

/-!
# A stationary family over an interval of signed shifts

At a single window all zeros obey strict bounds. Compactness in the
normalized inward motion keeps these bounds relative to the same
reference marks when the signed shift varies.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

/-- A connected set of physical placements with both gaps zero and a
whole closed interval of shifts around the reference shift. -/
structure StationaryInterval (f g : ℝ → ℝ) (r x u : ℝ) (C : Set DepthTriple) : Prop where
  compact : IsCompact C
  connected : IsConnected C
  bounds : ∀ p ∈ C, StationaryBounds r x u p
  stationary : ∀ p ∈ C, FixedShiftStationary f g (p.2.1-p.1) p.1 p.2.1 p.2.2
  shifts : ∃ a b : ℝ, x-r ∈ Ioo a b ∧ (fun p : DepthTriple => p.2.1-p.1) '' C = Icc a b

variable {f g F G : ℝ → ℝ} {r x u H a b v w : ℝ}

theorem StationaryInterval.bounded {C : Set DepthTriple}
    (c : StationaryInterval f g r x u C) (hf : InCone f) (hg : InCone g)
    (p : DepthTriple) (hp : p ∈ C) : cutoff p < 3 * max r x :=
  (c.bounds p hp).bounded (c.stationary p hp) hf hg

namespace StationaryWindow

private def valid (f g : ℝ → ℝ) (r x u : ℝ) : Set ℝ :=
  {D | 0 < clip f g r (r+D) u 0 ∧ clip f g r (r+D) u (min r (r+D)) < 0 ∧
    ∀ t : I, clip f g r (r+D) u (step r (r+D) t) = 0 →
      StationaryBounds r x u (point f g r (r+D) (step r (r+D) t))}

private theorem valid_open (cf : Continuous f) (cg : Continuous g) (r x u : ℝ) :
    IsOpen (valid f g r x u) := by
  let X := fun D : ℝ => r+D
  have cx : Continuous X := continuous_const.add continuous_id
  let J (p : ℝ × I) := clip f g r (X p.1) u (step r (X p.1) p.2)
  let P (p : ℝ × I) := point f g r (X p.1) (step r (X p.1) p.2)
  have cj : Continuous J := continuous_clip cf cg continuous_const cx continuous_const
  have cp : Continuous P := continuous_point cf cg continuous_const cx
  let bad := {p | J p = 0} ∩ P ⁻¹' {z | StationaryBounds r x u z}ᶜ
  have cb : IsClosed bad := (isClosed_eq cj continuous_const).inter
    ((StationaryBounds.open_set r x u).isClosed_compl.preimage cp)
  have clear : IsOpen (Prod.fst '' bad)ᶜ :=
    (isClosedMap_fst_of_compactSpace bad cb).isOpen_compl
  have e : valid f g r x u = {D | 0 < clip f g r (r+D) u 0} ∩
      ({D | clip f g r (r+D) u (min r (r+D)) < 0} ∩ (Prod.fst '' bad)ᶜ) := by
    ext D
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro h ⟨⟨_,t⟩,⟨hz,no⟩,rfl⟩
      exact no (h t hz)
    intro h t z
    by_contra fail
    exact h ⟨(D,t),⟨z,fail⟩,rfl⟩
  rw [e]
  refine (isOpen_lt continuous_const ?_).inter ((isOpen_lt ?_ continuous_const).inter clear)
  all_goals unfold clip earlierResidual earlierHeight; fun_prop

/-- Even with only weak outer deficit at u, there is a compact connected
family spanning a neighborhood of x−r. All its outer marks exceed r+u,x+u,
and its inner marks are strictly below r,x. -/
theorem interval (d : StationaryWindow f g r x u) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) :
    ∃ C, StationaryInterval f g r x u C := by
  have mem : x-r ∈ valid f g r x u := by
    simp only [valid,mem_setOf_eq,add_sub_cancel]
    exact ⟨d.start,d.stop hf hg,fun t => d.bounds hf hg (d.step_mem t)⟩
  obtain ⟨a,b,_,h,sub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds ((valid_open cf cg r x u).mem_nhds mem)
  have inside := mem_interior_iff_mem_nhds.mpr h
  rw [interior_Icc] at inside
  let K := Icc a b
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (inside.1.trans inside.2).le)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let X : K → ℝ := fun D => r + D.val
  have cx : Continuous X := continuous_const.add continuous_subtype_val
  obtain ⟨Z,co,cn,good,all⟩ := project_bounds (R := fun _ : K => r) (U := fun _ => u)
    hf hg cf cg continuous_const cx continuous_const
    (fun D => (sub D.property).1) (fun D => (sub D.property).2.1) (fun _ => x)
    (fun D => (sub D.property).2.2)
  have eq (p : K × DepthTriple) (hp : p ∈ Z) : p.2.2.1 - p.2.1 = p.1.val := by
    rw [(good p hp).2.shift]
    unfold X
    ring
  refine ⟨Prod.snd '' Z,co.image continuous_snd,cn.image _ continuous_snd.continuousOn,
    ?_,?_,a,b,inside,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (good p hp).1
  · rintro _ ⟨p,hp,rfl⟩
    have z := (good p hp).2
    rw [z.shift]
    exact z
  ext D
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change p.2.2.1 - p.2.1 ∈ Icc a b
    rw [eq p hp]
    exact p.1.property
  intro hd
  obtain ⟨p,hp⟩ := all ⟨D,hd⟩
  exact ⟨p,⟨_,hp,rfl⟩,eq _ hp⟩

end StationaryWindow

/-- Use the larger outer-gap root as a strict lower barrier for the
entire continued family. -/
theorem EarlierSegments.window (d : EarlierSegments f g F G r x H a b u v w) :
    StationaryWindow f g r x b := by
  have p := d.move.1.trans d.move.2
  exact ⟨p.trans_le (min_le_left _ _),p.trans_le (min_le_right _ _),
    d.shift.trans d.upper.1,d.inner.symm ▸ d.upper.2,
    d.before _ (left_mem_Ico.mpr d.earlier.1),d.zeroB.le⟩

theorem EarlierSegments.interval (d : EarlierSegments f g F G r x H a b u v w)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g) :
    ∃ C, StationaryInterval f g r x b C :=
  d.window.interval hf hg cf cg

end SquarePeg.ArcReturn.PairedDepths
end
