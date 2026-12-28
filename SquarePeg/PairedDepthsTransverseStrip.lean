import SquarePeg.RootProjection
import SquarePeg.StripCrossing
import Mathlib.Topology.UrysohnsLemma

/-! # Transverse continua on a labelled strip -/

namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y]

omit [CompactSpace Y] [ConnectedSpace Y] in
private theorem trim_strip {G Ψ : I × Y → ℝ} (cg : Continuous G)
    {S : Set (I × Y)} (cs : IsCompact S) (ks : IsConnected S)
    (zero : ∀ p ∈ S, 0 ≤ G p → Ψ p = 0)
    (bot : ∀ y, G (0,y) < 0) (top : ∀ p ∈ S, p.1 = 1 → 0 < G p)
    (full : ∀ t : I, ∃ y, (t,y) ∈ S) :
    ∃ C : Set (I × Y), IsCompact C ∧ IsConnected C ∧ (∀ p ∈ C, 0 ≤ G p ∧ Ψ p = 0) ∧
      (∃ p ∈ C, p.1 = 1) ∧ (∃ p ∈ C, G p = 0) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp ks
  let d (x : S) : ℝ := max (G x) 0 + (1 - (x.val.1 : ℝ))
  have pos (x : S) : 0 < d x := by
    unfold d
    rcases lt_or_eq_of_le x.val.1.property.2 with h|h
    · exact add_pos_of_nonneg_of_pos (le_max_right _ _) (sub_pos.mpr h)
    exact add_pos_of_pos_of_nonneg
      ((top _ x.property (Subtype.ext h)).trans_le (le_max_left _ _)) (sub_nonneg.mpr h.le)
  let f (x : S) := G x / d x
  have cf : Continuous f := (cg.comp continuous_subtype_val).div
    (show Continuous d by unfold d; fun_prop) (fun x => (pos x).ne')
  obtain ⟨u,hu⟩ := full 0
  obtain ⟨v,hv⟩ := full 1
  let a : S := ⟨(0,u),hu⟩
  let b : S := ⟨(1,v),hv⟩
  have lo : f a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (bot u).le (pos a).le
  have hi : 1 ≤ f b := by
    apply (le_div_iff₀ (pos b)).mpr
    simp [d,b,max_eq_left (top (1,v) hv rfl).le]
  obtain ⟨T,ct,kt,⟨x,hx,ex⟩,⟨y,hy,ey⟩,bounds⟩ :=
    Exchange.strip_crossing cf zero_lt_one a b lo hi
  refine ⟨Subtype.val '' T,ct.image continuous_subtype_val,
    kt.image _ continuous_subtype_val.continuousOn,?_,⟨y,⟨y,hy,rfl⟩,?_⟩,
    ⟨x,⟨x,hx,rfl⟩,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    have nz : 0 ≤ G z := by
      simpa using (le_div_iff₀ (pos z)).mp (bounds z hz).1
    exact ⟨nz,zero _ z.property nz⟩
  · have e := (div_eq_iff (pos y).ne').mp ey
    unfold d at e
    apply Subtype.ext
    change (y.val.1 : ℝ) = 1
    linarith [le_max_left (G y) (0:ℝ),y.val.1.property.2]
  simpa using (div_eq_iff (pos x).ne').mp ex

theorem transverse_strip (G Ψ : I × Y → ℝ) (label : Y → ℝ)
    (cg : Continuous G) (cp : Continuous Ψ) (cl : Continuous label) (a b : Y)
    (bot : ∀ y, G (0,y) < 0) (edge : ∀ t, G (t,a) < 0 ∧ G (t,b) < 0)
    (opp : label a * label b < 0) (avoid : ∀ y, G (1,y) ≤ 0 → label y ≠ 0)
    (agree : ∀ y, G (1,y) = 0 → 0 < label y * Ψ (1,y)) :
    ∃ C : Set (I × Y), IsCompact C ∧ IsConnected C ∧ (∀ p ∈ C, 0 ≤ G p ∧ Ψ p = 0) ∧
      (∃ p ∈ C, p.1 = 1) ∧ (∃ p ∈ C, G p = 0) := by
  let K := {p | 0 ≤ G p}
  let B := {p : I × Y | p.2 = a ∨ p.2 = b} ∪
    {p | p.1 = 1 ∧ G p ≤ 0 ∧ label p.2 * Ψ p ≤ 0}
  have ck : IsClosed K := isClosed_le continuous_const cg
  have cb : IsClosed B := ((isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)).union
    ((isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_le cg continuous_const).inter
        (isClosed_le ((cl.comp continuous_snd).mul cp) continuous_const)))
  have dis : Disjoint K B := by
    apply disjoint_left.mpr
    rintro ⟨t,y⟩ h ((rfl|rfl)|⟨rfl,l,m⟩)
    · exact not_le_of_gt (edge t).1 h
    · exact not_le_of_gt (edge t).2 h
    exact not_le_of_gt (agree y (le_antisymm l h)) m
  obtain ⟨w,wk,wb,range⟩ := exists_continuous_zero_one_of_isClosed ck cb dis
  let J (p : I × Y) := (1 - w p) * Ψ p + w p * label p.2
  have cj : Continuous J := by unfold J; fun_prop
  have side (p) (h : p ∈ B) : J p = label p.2 := by simp [J,wb h]
  have left (t : I) : J (t,a) = label a := side _ (.inl (.inl rfl))
  have right (t : I) : J (t,b) = label b := side _ (.inl (.inr rfl))
  have cross : ∃ S : Set (I × Y), IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, J p = 0) ∧ ∀ t : I, ∃ y, (t,y) ∈ S := by
    rcases mul_neg_iff.mp opp with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Exchange.continuum_projection J cj b a (fun t => (right t).trans_lt hb)
        (fun t => ha.trans_eq (left t).symm)
    exact Exchange.continuum_projection J cj a b (fun t => (left t).trans_lt ha)
      (fun t => hb.trans_eq (right t).symm)
  obtain ⟨S,cs,ks,z,full⟩ := cross
  refine trim_strip cg cs ks ?_ bot ?_ full
  · intro p hp h
    simpa [J,wk (show p ∈ K from h)] using z p hp
  rintro ⟨t,y⟩ hp rfl
  apply lt_of_not_ge
  intro neg
  have e := z _ hp
  by_cases bad : label y * Ψ (1,y) ≤ 0
  · exact avoid y neg ((side _ (.inr ⟨rfl,neg,bad⟩)).symm.trans e)
  have h := lt_of_not_ge bad
  have sq : 0 < label y * label y := mul_self_pos.mpr (avoid y neg)
  have mix : 0 < (1 - w (1,y)) * (label y * Ψ (1,y)) + w (1,y) * (label y * label y) := by
    rcases (range (1,y)).1.eq_or_lt with eq|lt
    · rw [← eq]; simpa using h
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (range (1,y)).2) h.le) (mul_pos lt sq)
  unfold J at e
  apply mix.ne'
  linear_combination label y * e

end SquarePeg.ArcReturn.PairedDepths
