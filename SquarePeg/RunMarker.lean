import SquarePeg.RunSeries
import SquarePeg.JumpMark

/-! Local injectivity along an arbitrary real lift and one continuous
extension of all earlier marks, including limit points on the diagonal. -/
noncomputable section
namespace SquarePeg.SidePasting.Calibrated
open Set Filter Topology

variable {γ : ℝ → ℂ} {a : Sectors γ} (h : Calibrated a)
include h

theorem local_chart (x : ℝ) :
    ∃ A, IsCompact A ∧ InjOn γ A ∧ x ∈ A ∧
      ∀ᶠ y in 𝓝 (γ x), a.ρ y = 0 → y ∈ γ '' A := by
  let A := Icc (x-1/4) (x+1/4)
  have inj : InjOn γ A := by
    intro u hu v hv e
    rcases lt_trichotomy u v with l|l|l
    · exact (h.ne (sub_pos.mpr l) (by linarith [hu.1,hv.2]) e).elim
    · exact l
    exact (h.ne (sub_pos.mpr l) (by linarith [hu.2,hv.1]) e.symm).elim
  let B := Icc (x-1/2) (x-1/4) ∪ Icc (x+1/4) (x+1/2)
  have closed : IsClosed (γ '' B) :=
    ((isCompact_Icc.union isCompact_Icc).image h.cont).isClosed
  have avoid : γ x ∉ γ '' B := by
    rintro ⟨v,m,e⟩
    rcases m with m|m
    · exact h.ne (u := v) (v := x) (by linarith [m.2]) (by linarith [m.1]) e
    exact h.ne (u := x) (v := v) (by linarith [m.1]) (by linarith [m.2]) e.symm
  refine ⟨A,isCompact_Icc,inj,⟨by linarith,by linarith⟩,?_⟩
  filter_upwards [closed.isOpen_compl.mem_nhds avoid] with y hy
  intro e
  obtain ⟨v,rfl⟩ := (a.boundary y).mp e
  let n : ℤ := ⌊v-x+1/2⌋
  have le : (n:ℝ) ≤ v-x+1/2 := Int.floor_le _
  have lt : v-x+1/2 < n+1 := Int.lt_floor_add_one _
  refine ⟨v-n,?_,h.int_period n v⟩
  constructor
  · by_contra! b
    exact hy ⟨v-n,Or.inl ⟨by linarith,b.le⟩,h.int_period n v⟩
  by_contra! b
  exact hy ⟨v-n,Or.inr ⟨b.le,by linarith⟩,h.int_period n v⟩

omit h in
/-- Work in a compact interval of parameter offsets. Even for an
unbounded window the projection of the closed graph is closed. -/
theorem extend_lower (cont : Continuous γ) (ne : ∀ {u v : ℝ}, 0 < v-u → v-u < 1 → γ u ≠ γ v)
    {F : Plane → ℂ} (c : Continuous F)
    (diag : ∀ x, F (x,x) = γ x) :
    ∃ g : Plane → ℝ, Continuous g ∧ (∀ x, g (x,x) = x) ∧
      ∀ (z : Plane) t, t ∈ Icc (z.1-1/2) z.1 → F z = γ t → g z = t := by
  let U := Icc (-1/2:ℝ) 0
  let C := {y : Plane × U | F y.1 = γ (y.1.1 + y.2.val)}
  have cl : IsClosed C := isClosed_eq (c.comp continuous_fst)
    (cont.comp ((continuous_fst.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)))
  let S := Prod.fst '' C
  have cs : IsClosed S := isClosedMap_fst_of_compactSpace C cl
  have ex (x : S) : ∃ t : U, (x.val,t) ∈ C := by
    obtain ⟨⟨y,t⟩,hy,e⟩ := x.property
    change y = x.val at e
    subst y
    exact ⟨t,hy⟩
  choose f hf using ex
  have un (x : S) (t : U) (e : (x.val,t) ∈ C) : f x = t := by
    have eq : γ (x.val.1 + (f x).val) = γ (x.val.1 + t.val) :=
      (show F x.val = _ from hf x).symm.trans e
    apply Subtype.ext
    rcases lt_trichotomy (f x).val t.val with l|l|l
    · exact (ne (u := x.val.1 + (f x).val) (v := x.val.1 + t.val)
        (by linarith) (by linarith [(f x).property.1,t.property.2]) eq).elim
    · exact l
    exact (ne (u := x.val.1 + t.val) (v := x.val.1 + (f x).val)
      (by linarith) (by linarith [(f x).property.2,t.property.1]) eq.symm).elim
  have cf : Continuous f := by
    rw [continuous_iff_isClosed]
    intro A ca
    have e : f ⁻¹' A = Subtype.val ⁻¹' (Prod.fst '' (C ∩ Prod.snd ⁻¹' A)) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x.val,f x),⟨hf x,hx⟩,rfl⟩
      rintro ⟨⟨y,t⟩,⟨cy,ty⟩,eq⟩
      change y = x.val at eq
      subst y
      change f x ∈ A
      rwa [un x t cy]
    rw [e]
    exact (isClosedMap_fst_of_compactSpace _ (cl.inter (ca.preimage continuous_snd))).preimage
      continuous_subtype_val
  obtain ⟨g,cg,hg⟩ := Run.extend_mark cs (fun x => x.val.1 + (f x).val)
    ((continuous_fst.comp continuous_subtype_val).add (continuous_subtype_val.comp cf))
  have hit (z : Plane) (t) (m : t ∈ Icc (z.1-1/2) z.1) (e : F z = γ t) : g z = t := by
    let w : U := ⟨t-z.1,by constructor <;> linarith [m.1,m.2]⟩
    have cw : (z,w) ∈ C := by
      change F z = γ (z.1 + (t-z.1))
      rwa [add_sub_cancel]
    let x : S := ⟨z,⟨(z,w),cw,rfl⟩⟩
    change g x.val = t
    rw [hg,un x w cw]
    exact add_sub_cancel z.1 t
  exact ⟨g,cg,fun x => hit (x,x) x ⟨by dsimp; linarith,le_rfl⟩ (diag x),hit⟩

theorem earlier_extension {F : Plane → ℂ} (c : Continuous F)
    (diag : ∀ x, F (x,x) = γ x) :
    ∃ g : Plane → ℝ, Continuous g ∧ (∀ x, g (x,x) = x) ∧
      ∀ (z : Plane) t, t ∈ Icc (z.1-1/2) z.1 → F z = γ t → g z = t :=
  extend_lower h.cont h.ne c diag

end SquarePeg.SidePasting.Calibrated
