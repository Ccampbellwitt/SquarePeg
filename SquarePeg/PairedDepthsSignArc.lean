import SquarePeg.PairedDepthsShareSeparation
import Mathlib.Topology.Order.IntermediateValue

/-! # Positive arcs and negative runs between opposite stationary signs -/

namespace SquarePeg.ArcReturn.PairedDepths
open Set

def SignArc (A B : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧
    (∀ z ∈ Icc a b, 0 ≤ A z ∧ 0 ≤ B z ∧ 0 < A z + B z) ∧
    ((A a = 0 ∧ B b = 0) ∨ (B a = 0 ∧ A b = 0))

def NegativeRun (A B : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ A a + B a = 0 ∧ A b + B b = 0 ∧
    A a * A b < 0 ∧ (∀ z ∈ Ioo a b, A z + B z < 0) ∧ SignArc (-A) (-B) a b

variable {l r u v : ℝ} {A B : ℝ → ℝ}

private theorem ordered_gap {S T : Set ℝ} (cs : IsClosed S) (ct : IsClosed T)
    (dis : ∀ z ∈ Icc l r, z ∈ S → z ∉ T)
    (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) (uv : u ≤ v) (su : u ∈ S) (tv : v ∈ T) :
    ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ a ∈ S ∧ b ∈ T ∧
      ∀ z ∈ Ioo a b, z ∉ S ∧ z ∉ T := by
  obtain ⟨a, ⟨⟨ua,av⟩,sa⟩, last⟩ :=
    (isCompact_Icc.inter_right cs).exists_isGreatest
      (show (Icc u v ∩ S).Nonempty from ⟨u,⟨le_rfl,uv⟩,su⟩)
  obtain ⟨b, ⟨⟨ab,bv⟩,tb⟩, first⟩ :=
    (isCompact_Icc.inter_right ct).exists_isLeast
      (show (Icc a v ∩ T).Nonempty from ⟨v,⟨av,le_rfl⟩,tv⟩)
  have ne : a ≠ b := by
    rintro rfl
    exact dis a ⟨hu.1.trans ua,av.trans hv.2⟩ sa tb
  refine ⟨a,b,hu.1.trans ua,lt_of_le_of_ne ab ne,bv.trans hv.2,sa,tb,?_⟩
  intro z hz
  exact ⟨fun sz => not_le.mpr hz.1 (last ⟨⟨ua.trans hz.1.le,hz.2.le.trans bv⟩,sz⟩),
    fun tz => not_le.mpr hz.2 (first ⟨⟨hz.1.le,hz.2.le.trans bv⟩,tz⟩)⟩

theorem sign_gap_between {S T : Set ℝ} (cs : IsClosed S) (ct : IsClosed T)
    (dis : ∀ z ∈ Icc l r, z ∈ S → z ∉ T)
    (hu : u ∈ Icc l r) (hv : v ∈ Icc l r)
    (ends : (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧
      ((a ∈ S ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ S)) ∧ ∀ z ∈ Ioo a b, z ∉ S ∧ z ∉ T := by
  have aux : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ∈ S → y ∈ T →
      ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ ((a ∈ S ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ S)) ∧
        ∀ z ∈ Ioo a b, z ∉ S ∧ z ∉ T := by
    intro x hx y hy sx ty
    rcases le_total x y with h | h
    · obtain ⟨a,b,la,ab,br,sa,tb,g⟩ := ordered_gap cs ct dis hx hy h sx ty
      exact ⟨a,b,la,ab,br,Or.inl ⟨sa,tb⟩,g⟩
    · obtain ⟨a,b,la,ab,br,ta,sb,g⟩ :=
        ordered_gap ct cs (fun z hz tz sz => dis z hz sz tz) hy hx h ty sx
      exact ⟨a,b,la,ab,br,Or.inr ⟨ta,sb⟩,fun z hz => (g z hz).symm⟩
  exact ends.elim (fun h => aux u hu v hv h.1 h.2) (fun h => aux v hv u hu h.2 h.1)

theorem sign_arc (ca : Continuous A) (cb : Continuous B) (lr : l ≤ r)
    (nz : ∀ z ∈ Icc l r, ¬ (A z = 0 ∧ B z = 0))
    (nn : ∀ z ∈ Icc l r, 0 ≤ A z + B z)
    (ends : (A l ≤ 0 ∧ B r ≤ 0) ∨ (B l ≤ 0 ∧ A r ≤ 0)) :
    SignArc A B l r := by
  have dis : ∀ z ∈ Icc l r, A z ≤ 0 → ¬ B z ≤ 0 := by
    intro z hz az bz
    exact nz z hz ⟨by linarith [nn z hz],by linarith [nn z hz]⟩
  obtain ⟨a,b,la,ab,br,e,g⟩ := sign_gap_between
    (isClosed_le ca continuous_const) (isClosed_le cb continuous_const)
    dis (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) ends
  have sub : Icc a b ⊆ {z | 0 ≤ A z} ∩ {z | 0 ≤ B z} := by
    rw [← closure_Ioo ab.ne]
    apply closure_minimal _ ((isClosed_le continuous_const ca).inter
      (isClosed_le continuous_const cb))
    intro z hz
    have p : ¬ A z ≤ 0 := (g z hz).1
    have q : ¬ B z ≤ 0 := (g z hz).2
    exact ⟨(not_le.mp p).le,(not_le.mp q).le⟩
  refine ⟨a,b,la,ab,br,?_,?_⟩
  · intro z hz
    obtain ⟨az,bz⟩ : 0 ≤ A z ∧ 0 ≤ B z := sub hz
    refine ⟨az,bz,?_⟩
    apply lt_of_not_ge
    intro h
    exact nz z (Icc_subset_Icc la br hz) ⟨by linarith,by linarith⟩
  · have x := sub (left_mem_Icc.mpr ab.le)
    have y := sub (right_mem_Icc.mpr ab.le)
    exact e.imp (fun h => ⟨le_antisymm h.1 x.1,le_antisymm h.2 y.2⟩)
      (fun h => ⟨le_antisymm h.1 x.2,le_antisymm h.2 y.1⟩)

private theorem opposite_ends (ha : A l + B l = 0) (hb : A r + B r = 0)
    (h : A l * A r < 0) : (A l ≤ 0 ∧ B r ≤ 0) ∨ (B l ≤ 0 ∧ A r ≤ 0) := by
  rcases mul_neg_iff.mp h with h | h
  · exact Or.inr ⟨by linarith [h.1],h.2.le⟩
  · exact Or.inl ⟨h.1.le,by linarith [h.2]⟩

theorem arc_or_run (ca : Continuous A) (cb : Continuous B)
    (nz : ∀ z ∈ Icc l r, ¬ (A z = 0 ∧ B z = 0))
    (hu : u ∈ Icc l r) (hv : v ∈ Icc l r)
    (zu : A u + B u = 0) (zv : A v + B v = 0) (opp : A u * A v < 0) :
    SignArc A B l r ∨ NegativeRun A B l r := by
  let S := {z | A z + B z = 0} ∩ {z | A z ≤ 0}
  let T := {z | A z + B z = 0} ∩ {z | 0 ≤ A z}
  have cs : IsClosed S := (isClosed_eq (ca.add cb) continuous_const).inter
    (isClosed_le ca continuous_const)
  have ct : IsClosed T := (isClosed_eq (ca.add cb) continuous_const).inter
    (isClosed_le continuous_const ca)
  have dis : ∀ z ∈ Icc l r, z ∈ S → z ∉ T := by
    intro z hz sz tz
    have az : A z = 0 := le_antisymm sz.2 tz.2
    exact nz z hz ⟨az,by linarith [show A z + B z = 0 from sz.1]⟩
  have ends : (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S) := by
    rcases mul_neg_iff.mp opp with h | h
    · exact Or.inr ⟨⟨zu,h.1.le⟩,⟨zv,h.2.le⟩⟩
    · exact Or.inl ⟨⟨zu,h.1.le⟩,⟨zv,h.2.le⟩⟩
  obtain ⟨a,b,la,ab,br,e,g⟩ := sign_gap_between cs ct dis hu hv ends
  have za : A a + B a = 0 := e.elim (fun h => h.1.1) (fun h => h.1.1)
  have zb : A b + B b = 0 := e.elim (fun h => h.2.1) (fun h => h.2.1)
  have sub := Icc_subset_Icc la br
  have an : A a ≠ 0 := fun h => nz a (sub (left_mem_Icc.mpr ab.le)) ⟨h,by linarith⟩
  have bn : A b ≠ 0 := fun h => nz b (sub (right_mem_Icc.mpr ab.le)) ⟨h,by linarith⟩
  have neg : A a * A b < 0 := by
    rcases e with h | h
    · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne h.1.2 an) (lt_of_le_of_ne h.2.2 bn.symm)
    · exact mul_neg_of_pos_of_neg (lt_of_le_of_ne h.1.2 an.symm) (lt_of_le_of_ne h.2.2 bn)
  have gap : ∀ z ∈ Ioo a b, A z + B z ≠ 0 := by
    intro z hz h
    rcases le_total (A z) 0 with le | le
    · exact (g z hz).1 ⟨h,le⟩
    · exact (g z hz).2 ⟨h,le⟩
  by_cases nn : ∀ z ∈ Icc a b, 0 ≤ A z + B z
  · obtain ⟨x,y,ax,xy,yb,k,j⟩ :=
      sign_arc ca cb ab.le (fun z hz => nz z (sub hz)) nn (opposite_ends za zb neg)
    exact Or.inl ⟨x,y,la.trans ax,xy,yb.trans br,k,j⟩
  push_neg at nn
  obtain ⟨x,hx,h⟩ := nn
  have xi : x ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩ <;> rintro rfl <;> linarith
  have n : ∀ z ∈ Ioo a b, A z + B z < 0 := by
    intro z hz
    apply lt_of_not_ge
    intro ge
    obtain ⟨w,hw,eq⟩ := isPreconnected_Ioo.intermediate_value xi hz
      (ca.add cb).continuousOn (show (0 : ℝ) ∈ Icc (A x + B x) (A z + B z) from ⟨h.le,ge⟩)
    exact gap w hw eq
  refine Or.inr ⟨a,b,la,ab,br,za,zb,neg,n,?_⟩
  have aux : ∀ z ∈ Icc a b, A z + B z ≤ 0 := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | lz
    · exact za.le
    rcases hz.2.eq_or_lt with rfl | zr
    · exact zb.le
    exact (n z ⟨lz,zr⟩).le
  apply sign_arc ca.neg cb.neg ab.le
  · simpa using (show ∀ z ∈ Icc a b, ¬ (A z = 0 ∧ B z = 0) from fun z hz => nz z (sub hz))
  · intro z hz
    linarith [aux z hz]
  · apply opposite_ends (A := -A) (B := -B) (l := a) (r := b)
    · simp only [Pi.neg_apply]; linarith
    · simp only [Pi.neg_apply]; linarith
    · simpa using neg

end SquarePeg.ArcReturn.PairedDepths
