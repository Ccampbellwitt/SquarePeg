import SquarePeg.PairedDepthsTerrain
import SquarePeg.PairedDepthsInherited
import Mathlib.Topology.UrysohnsLemma

/-!
# Selecting upper tangential zeros from the inner lift

Separate the top from a low positive face on the compact part of the
tangential zero set where the normal derivative is nonnegative. The
critical point condition makes this derivative strictly positive there.
Projecting a connected crossing into the inner chart would contradict
the separation of exit bands. A clopen partition gives a continuous
mask on the whole ambient space.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Set

variable {D : Vec → Vec} {U : Vec → ℝ} {T δ L : ℝ} {f g : ℝ → ℝ}

private def upperBand (D : Vec → Vec) (T δ : ℝ) : Set Vec :=
  {x ∈ domain | Tangent D x ∧ 0 ≤ D x 0 ∧ δ ≤ 2*(T*x 0)}

private theorem compact_upperBand (reg : RegularBox U D) (T δ : ℝ) :
    IsCompact (upperBand D T δ) := by
  have c (i : Axis) : Continuous (fun x => D x i) := (continuous_apply i).comp reg.slopes
  unfold upperBand Tangent
  simp only [Set.setOf_and]
  apply domain_compact.inter_right
  exact ((isClosed_eq (c 1) continuous_const).inter (isClosed_eq (c 2) continuous_const)).inter
    ((isClosed_le continuous_const (c 0)).inter (isClosed_le continuous_const (by fun_prop)))

private theorem upperBand_pos (reg : RegularBox U D) (dp : 0 < δ)
    {x : Vec} (hx : x ∈ upperBand D T δ) : 0 < D x 0 := by
  rcases hx.2.2.1.eq_or_lt with e|p
  · have z : ∀ i, D x i = 0 := by
      intro i
      fin_cases i
      · exact e.symm
      · exact hx.2.1.1
      · exact hx.2.1.2
    have n := hx.2.2.2
    rw [(reg.critical x hx.1 z).1, mul_zero, mul_zero] at n
    exact (not_lt_of_ge n dp).elim
  exact p

/-- The inner angle lift separates the upper selected part from all
other tangencies and from the forbidden faces of the box. -/
theorem selected_of_inner (w : CornerLift (innerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (tp : 0 < T) (tl : 4*T ≤ L) (reg : RegularBox U D)
    {P : Vec → DepthTriple} (cp : Continuous P)
    (data : ∀ {x : Vec}, x ∈ domain → Tangent D x → 0 < D x 0 →
      0 < x 0 ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 ∧ NonnegativeInner f g (P x) ∧
      T*x 0 ≤ cutoff (P x) ∧ cutoff (P x) ≤ 2*(T*x 0)) :
    ∃ m, Selected D m := by
  obtain ⟨d,hd,sep⟩ := exit_band_separation w hf hg cf cg tp (by linarith)
  let S := upperBand D T d
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (compact_upperBand reg T d)
  let G : Set Vec := {x | 0 < x 0 ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 ∧ 0 < D x 0}
  have openG : IsOpen G :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        ((isOpen_Ioo.preimage (continuous_apply 2)).inter
          (isOpen_lt continuous_const ((continuous_apply 0).comp reg.slopes))))
  have prop (x : S) : x.val ∈ G ∧ NonnegativeInner f g (P x.val) ∧
      T*x.val 0 ≤ cutoff (P x.val) ∧ cutoff (P x.val) ≤ 2*(T*x.val 0) := by
    have pos := upperBand_pos reg hd.1 x.property
    obtain ⟨a,b,c,rest⟩ := data x.property.1 x.property.2.1 pos
    exact ⟨⟨a,b,c,pos⟩,rest⟩
  let low : Set Vec := {x | 2*(T*x 0) ≤ d}
  have cl : IsClosed low := isClosed_le (by fun_prop) continuous_const
  let top : Set S := {x | x.val 0 = 1}
  have ct : IsClosed top :=
    isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const
  have cb : IsClosed ((Subtype.val : S → Vec) ⁻¹' low) := cl.preimage continuous_subtype_val
  obtain ⟨V,hV,vl,vt⟩ := (OuterArc.clopen_separation_iff cb ct).mpr (by
    intro x hx
    apply disjoint_left.mpr
    intro y hy ht
    have cp' : Continuous (fun z : S => P z.val) := cp.comp continuous_subtype_val
    have a := (prop y).2.2.1
    rw [show y.val 0 = 1 from ht,mul_one] at a
    apply sep ((fun z : S => P z.val) '' connectedComponent x)
      (isClosed_connectedComponent.isCompact.image cp')
      (isConnected_connectedComponent.image _ cp'.continuousOn) _
      (P x.val) ⟨x,mem_connectedComponent,rfl⟩ (P y.val) ⟨y,hy,rfl⟩
      ((prop x).2.2.2.trans hx) a
    rintro _ ⟨z,_,rfl⟩
    have ub := mul_le_of_le_one_right tp.le (z.property.1 0).2
    exact ⟨(prop z).2.1, by linarith only [ub,tl,(prop z).2.2.2]⟩)
  let N : Set Vec := (Gᶜ ∪ low) ∪ Subtype.val '' V
  let H : Set Vec := Subtype.val '' Vᶜ
  have cn : IsClosed N := (openG.isClosed_compl.union cl).union
    (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
  have ch : IsClosed H := (hV.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have dis : Disjoint N H := by
    apply disjoint_left.mpr
    rintro _ hn ⟨x,hx,rfl⟩
    rcases hn with (bad|lo)|⟨y,hy,e⟩
    · exact bad (prop x).1
    · exact hx (vl lo)
    · exact hx ((Subtype.ext e : y=x) ▸ hy)
  obtain ⟨u,un,uh,_⟩ := exists_continuous_zero_one_of_isClosed cn ch dis
  refine ⟨fun x => 2*u x - 1, by fun_prop, ?_, ?_, ?_⟩
  · intro x hx tg
    by_cases n : x ∈ N
    · norm_num [un n]
    have g : x ∈ G := by
      by_contra bad
      exact n (Or.inl (Or.inl bad))
    have lo : d < 2*(T*x 0) := lt_of_not_ge fun a => n (Or.inl (Or.inr a))
    have xs : x ∈ S := ⟨hx,tg,g.2.2.2.le,lo.le⟩
    have h : x ∈ H := ⟨⟨x,xs⟩,fun v => n (Or.inr ⟨⟨x,xs⟩,v,rfl⟩),rfl⟩
    norm_num [uh h]
  · intro x _hx p
    change x ∈ G
    by_contra bad
    have e : x ∈ N := Or.inl (Or.inl bad)
    norm_num [un e] at p
  intro x hx xt tg pos
  have xs : x ∈ S := ⟨hx,tg,pos.le,by rw [xt,mul_one]; linarith [hd.2]⟩
  have h : x ∈ H :=
    ⟨⟨x,xs⟩,fun v => disjoint_left.mp vt v xt,rfl⟩
  norm_num [uh h]

/-- Transfer the outer lift to the chart needed for selection. -/
theorem selected_of_outer (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (tp : 0 < T) (tl : 12*T ≤ L) (reg : RegularBox U D)
    {P : Vec → DepthTriple} (cp : Continuous P)
    (data : ∀ {x : Vec}, x ∈ domain → Tangent D x → 0 < D x 0 →
      0 < x 0 ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 ∧ NonnegativeInner f g (P x) ∧
      T*x 0 ≤ cutoff (P x) ∧ cutoff (P x) ≤ 2*(T*x 0)) :
    ∃ m, Selected D m := by
  obtain ⟨v⟩ := inherit_inner w hf hg cf cg (show 0 < 4*T by positivity) (by linarith)
  exact selected_of_inner v hf hg cf cg tp le_rfl reg cp data

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
