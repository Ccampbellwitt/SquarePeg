import SquarePeg.PairedDepthsSignArc
import Mathlib.Topology.UrysohnsLemma

/-! # A continuous sign on the nonnegative part of an interval -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

structure RootLabel (A B : ℝ → ℝ) (l r : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : Continuous σ
  nz : ∀ y ∈ Icc l r, 0 ≤ A y + B y → σ y ≠ 0
  agree : ∀ y ∈ Icc l r, A y + B y = 0 → 0 < σ y * A y

variable {A B σ : ℝ → ℝ} {l r h H u v : ℝ}

private theorem joined_arc (ca : Continuous A) (cb : Continuous B)
    (nz : ∀ z ∈ Icc l r, ¬ (A z = 0 ∧ B z = 0))
    (hu : u ∈ Icc l r) (hv : v ∈ Icc l r)
    (n : A u ≤ 0) (p : B v ≤ 0)
    (ok : ∀ z ∈ uIcc u v, 0 ≤ A z + B z) : SignArc A B l r := by
  have hr := uIcc_subset_Icc hu hv
  obtain ⟨a,b,x,ab,y,f,g⟩ := sign_arc ca cb (show min u v ≤ max u v from min_le_max)
    (fun z hz => nz z (hr hz)) ok (by
      rcases le_total u v with left|right
      · rw [min_eq_left left,max_eq_right left]; exact .inl ⟨n,p⟩
      rw [min_eq_right right,max_eq_left right]; exact .inr ⟨p,n⟩)
  exact ⟨a,b,(le_min hu.1 hv.1).trans x,ab,y.trans (max_le hu.2 hv.2),f,g⟩

/-- Without a positive passage, the stationary signs extend without
vanishing anywhere on the nonnegative locus. -/
theorem root_label (ca : Continuous A) (cb : Continuous B)
    (nz : ∀ z ∈ Icc l r, ¬ (A z = 0 ∧ B z = 0))
    (no : ¬ SignArc A B l r) : ∃ σ, RootLabel A B l r σ := by
  let K := Icc l r ∩ {y | 0 ≤ A y+B y}
  have ck : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (ca.add cb))
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let N := {y : K | A y ≤ 0}
  let P := {y : K | B y ≤ 0}
  have cn : IsClosed N := isClosed_le (ca.comp continuous_subtype_val) continuous_const
  have cp : IsClosed P := isClosed_le (cb.comp continuous_subtype_val) continuous_const
  have dis : ∀ x ∈ N, Disjoint (connectedComponent x) P := by
    intro x hx
    apply disjoint_left.mpr
    intro y hy py
    apply no
    apply joined_arc ca cb nz x.property.1 y.property.1 hx py
    have k := isConnected_connectedComponent (x := x)
    have c := (k.image Subtype.val continuous_subtype_val.continuousOn).isPreconnected
    intro z hz
    obtain ⟨w,_,rfl⟩ := c.ordConnected.uIcc_subset
      (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hy) hz
    exact w.property.2
  obtain ⟨V,cv,vn,vp⟩ := (OuterArc.clopen_separation_iff cn cp).mpr dis
  have i := (cv.isClosed.isCompact.image continuous_subtype_val).isClosed
  have j := (cv.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have sep : Disjoint (Subtype.val '' V) (Subtype.val '' Vᶜ) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy ((Subtype.ext e : y = x).symm ▸ hx)
  obtain ⟨w,z,o,_⟩ := exists_continuous_zero_one_of_isClosed i j sep
  refine ⟨fun y => 2*w y-1,by fun_prop,?_,?_⟩
  · intro y hy up
    let x : K := ⟨y,hy,up⟩
    by_cases q : x ∈ V
    · have e : w y = 0 := z (mem_image_of_mem _ q)
      norm_num [e]
    have e : w y = 1 := o (mem_image_of_mem _ (show x ∈ Vᶜ from q))
    norm_num [e]
  intro y hy eq
  let x : K := ⟨y,hy,eq.ge⟩
  rcases lt_trichotomy (A y) 0 with n|zero|p
  · have e : w y = 0 := z (mem_image_of_mem _ (vn (show x ∈ N from n.le)))
    simp [e,n]
  · exact False.elim (nz _ hy ⟨zero,by linarith⟩)
  have ex : x ∈ Vᶜ := fun hx => disjoint_left.mp vp hx (show x ∈ P from
    show B y ≤ 0 by linarith)
  have e : w y = 1 := o (mem_image_of_mem _ ex)
  norm_num [e,p]

theorem RootLabel.approach (q : RootLabel A B l r σ)
    (lh : l ≤ h) (hu : h ≤ u) (ur : u ≤ r)
    (z : A u + B u = 0) (n : ∀ y ∈ Icc h u, 0 ≤ A y + B y) :
    0 < σ h * A u := by
  have p := q.agree u ⟨lh.trans hu,ur⟩ z
  by_contra! non
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hu (q.cont.mul continuous_const).continuousOn
    (show (0 : ℝ) ∈ Icc (σ h * A u) (σ u * A u) from ⟨non,p.le⟩)
  exact (mul_ne_zero (q.nz x (Icc_subset_Icc lh ur hx) (n x hx))
    (right_ne_zero_of_mul p.ne')) eq

theorem RootLabel.opposite (q : RootLabel A B l r σ)
    (lh : l ≤ h) (lH : l ≤ H) (hu : h ≤ u) (Hv : H ≤ v) (ur : u ≤ r) (vr : v ≤ r)
    (z : A u + B u = 0) (w : A v + B v = 0)
    (n : ∀ y ∈ Icc h u, 0 ≤ A y + B y) (m : ∀ y ∈ Icc H v, 0 ≤ A y + B y)
    (opp : A u * A v < 0) : σ h * σ H < 0 := by
  have p := mul_pos (q.approach lh hu ur z n) (q.approach lH Hv vr w m)
  rw [mul_mul_mul_comm] at p
  exact ((mul_pos_iff.mp p).resolve_left (fun w => opp.not_le w.2.le)).1

end SquarePeg.ArcReturn.PairedDepths
end
