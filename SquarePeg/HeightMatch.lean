import SquarePeg.RootProjection

/-!
# Connected equal-depth returns with a prescribed vertical sign

A crossing at one interior reference point fixes the vertical sign
on a connected set of equal-depth pairs. A second scalar crossing
then matches the first parameter to an arbitrary continuous index.
-/

namespace SquarePeg.Spokes

open Set
open scoped unitInterval

/-- The matching set projects onto all of X. The nonzero multiplier σ
permits either vertical order, with the same order fixed at the reference. -/
theorem height_match {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    {u : X → I} {C A : I → ℂ}
    (hu : Continuous u) (ur : ∀ x, u x ∈ Ioo (0:I) 1)
    (hc : Continuous C) (ha : Continuous A)
    (lo : ∀ t ∈ Ioo (0:I) 1, (A 1).re < (C t).re)
    (hi : ∀ t ∈ Ioo (0:I) 1, (C t).re < (A 0).re)
    (disj : ∀ t ∈ Ioo (0:I) 1, ∀ s, C t ≠ A s)
    {«σ» : ℝ} (nz : «σ» ≠ 0) {v : I} (hv : v ∈ Ioo (0:I) 1)
    (at_v : ∀ s, (A s).re = (C v).re → «σ» * (C v).im < «σ» * (A s).im) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (∀ z ∈ S, (A z.2).re = (C (u z.1)).re ∧ «σ» * (C (u z.1)).im < «σ» * (A z.2).im) ∧
      ∀ x : X, ∃ s : I, (x,s) ∈ S := by
  obtain ⟨l,_,least⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuousOn
  obtain ⟨r,_,greatest⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuousOn
  obtain ⟨a,pa,small⟩ := exists_between (lt_min (ur l).1 hv.1)
  obtain ⟨b,large,pb⟩ := exists_between (max_lt (ur r).2 hv.2)
  have av := small.trans_le (min_le_right _ _)
  have vb := lt_of_le_of_lt (le_max_right _ _) large
  have ab := (av.trans vb).le
  let J := Icc a b
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : ConnectedSpace J := isConnected_iff_connectedSpace.mp (isConnected_Icc ab)
  have mid (t : J) : t.val ∈ Ioo (0:I) 1 :=
    ⟨pa.trans_le t.property.1, lt_of_le_of_lt t.property.2 pb⟩
  let F := fun z : J × I => (A z.2).re - (C z.1.val).re
  have cf : Continuous F := by unfold F; fun_prop
  obtain ⟨L,kl,cl,el,full⟩ := Exchange.continuum_projection F cf 1 0
    (fun t => sub_neg.mpr (lo _ (mid t))) (fun t => sub_pos.mpr (hi _ (mid t)))
  have re (z : J × I) (hz : z ∈ L) : (A z.2).re = (C z.1.val).re :=
    sub_eq_zero.mp (el z hz)
  obtain ⟨s,hs⟩ := full ⟨v,av.le,vb.le⟩
  let H := fun z : J × I => «σ» * (A z.2).im - «σ» * (C z.1.val).im
  have ch : Continuous H := by unfold H; fun_prop
  have signed (z : J × I) (hz : z ∈ L) : «σ» * (C z.1.val).im < «σ» * (A z.2).im := by
    by_contra! no
    obtain ⟨y,hy,ey⟩ := cl.2.intermediate_value hz hs ch.continuousOn
      (show 0 ∈ Icc (H z) (H (⟨v,av.le,vb.le⟩,s)) from
        ⟨sub_nonpos.mpr no, (sub_pos.mpr (at_v s (re _ hs))).le⟩)
    exact disj _ (mid y.1) y.2 (Complex.ext (re y hy).symm
      (mul_left_cancel₀ nz (sub_eq_zero.mp ey)).symm)
  letI : CompactSpace L := isCompact_iff_compactSpace.mp kl
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp cl
  obtain ⟨s₀,h₀⟩ := full ⟨a,le_rfl,ab⟩
  obtain ⟨s₁,h₁⟩ := full ⟨b,ab,le_rfl⟩
  let G := fun z : X × L => z.2.val.1.val.val - (u z.1).val
  have cg : Continuous G := by unfold G; fun_prop
  have lower (x : X) : a < u x :=
    small.trans_le ((min_le_left _ _).trans (least (mem_univ x)))
  have upper (x : X) : u x < b :=
    lt_of_le_of_lt ((greatest (mem_univ x)).trans (le_max_left _ _)) large
  obtain ⟨S,ks,cs,es,proj⟩ := Exchange.continuum_projection G cg ⟨_,h₀⟩ ⟨_,h₁⟩
    (fun x => sub_neg.mpr (lower x)) (fun x => sub_pos.mpr (upper x))
  let q := fun z : X × L => (z.1,z.2.val.2)
  have cq : Continuous q := by unfold q; fun_prop
  refine ⟨q '' S,ks.image cq,cs.image q cq.continuousOn,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have idx : z.2.val.1.val = u z.1 := Subtype.ext (sub_eq_zero.mp (es z hz))
    simpa only [q,idx] using And.intro (re _ z.2.property) (signed _ z.2.property)
  · intro x
    obtain ⟨y,hy⟩ := proj x
    exact ⟨y.val.2,_,hy,rfl⟩

end SquarePeg.Spokes
