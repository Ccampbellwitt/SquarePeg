import SquarePeg.CrossingMask
import Mathlib.Topology.Order.ProjIcc

/-! # A parameter crossing on an exact scalar level

A connected sign change on every continuous parameter graph forces
a single compact connected crossing on the zero level. Compactness
is needed only on the incidence locus.
-/

namespace SquarePeg.LevelCrossing
open Set CrossingMask
open scoped unitInterval

variable {X : Type*} [MetricSpace X] {Z : Set (I × X)} {s : X → ℝ}

/-- A binary mask on the zero level stays away from its midpoint on
a uniform strip around that level inside the compact locus. -/
private theorem margin (hz : IsCompact Z) (cs : Continuous s) {d : ℝ} (hd : 0 < d)
    {h : I × X → ℝ} (ch : Continuous h)
    (binary : ∀ p ∈ {p ∈ Z | s p.2 = 0}, h p = 0 ∨ h p = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ d ∧ ∀ p ∈ Z, h p = 1/2 → ε < |s p.2| := by
  let K := {p ∈ Z | h p = 1/2}
  have ck : IsCompact K := hz.inter_right (isClosed_eq ch continuous_const)
  by_cases hk : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := ck.exists_isMinOn hk (cs.comp continuous_snd).abs.continuousOn
    have hne : s p.2 ≠ 0 := by
      intro he
      rcases binary p ⟨hp.1,he⟩ with e | e <;> linarith only [hp.2,e]
    have ha := abs_pos.mpr hne
    refine ⟨min d (|s p.2| / 2),lt_min hd (half_pos ha),min_le_left _ _,?_⟩
    intro q hq e
    exact lt_of_le_of_lt (min_le_right _ _)
      (lt_of_lt_of_le (half_lt_self ha) (hmin (show q ∈ K from ⟨hq,e⟩)))
  · exact ⟨d,hd,le_rfl,fun p hp e => (hk ⟨p,hp,e⟩).elim⟩

/-- Choosing the parameter as a clipped affine function of the scalar
puts its entire transition inside the strip furnished by the mask. -/
theorem level (hz : IsCompact Z) (cs : Continuous s) {d : ℝ} (hd : 0 < d)
    (test : ∀ f : X → I, Continuous f → ∃ S : Set X, IsConnected S ∧
      (∀ x ∈ S, (f x,x) ∈ Z) ∧ (∃ x ∈ S, s x ≤ -d) ∧ ∃ x ∈ S, d ≤ s x) :
    Crosses {p ∈ Z | s p.2 = 0} := by
  by_contra hn
  have ck : IsCompact {p ∈ Z | s p.2 = 0} :=
    hz.inter_right (isClosed_eq (cs.comp continuous_snd) continuous_const)
  obtain ⟨h,ch,h0,h1,bin,_⟩ := mask ck hn
  obtain ⟨ε,he,hed,hgap⟩ := margin hz cs hd ch bin
  let f : X → I := fun x => projIcc 0 1 zero_le_one ((s x + ε) / (2 * ε))
  have cf : Continuous f := continuous_projIcc.comp ((cs.add continuous_const).div_const _)
  have pos : 0 < 2 * ε := by linarith
  have left (x : X) (hx : s x ≤ -ε) : h (f x,x) = 0 := by
    have e : f x = 0 := projIcc_eq_zero.mpr ((div_le_iff₀ pos).mpr (by linarith))
    rw [e,h0]
  have right (x : X) (hx : ε ≤ s x) : h (f x,x) = 1 := by
    have e : f x = 1 := projIcc_eq_one.mpr ((le_div_iff₀ pos).mpr (by linarith))
    rw [e,h1]
  obtain ⟨S,ks,hs,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := test f cf
  have ca : Continuous (fun x => h (f x,x)) := ch.comp (cf.prodMk continuous_id)
  have hm : (1/2 : ℝ) ∈ Icc (h (f a,a)) (h (f b,b)) := by
    rw [left a (by linarith),right b (by linarith)]
    constructor <;> norm_num
  obtain ⟨x,hx,ex⟩ := ks.isPreconnected.intermediate_value ha hb ca.continuousOn hm
  change h (f x,x) = 1/2 at ex
  have ht : ε < |s x| := hgap _ (hs x hx) ex
  rcases lt_or_ge (s x) 0 with hneg | hpos
  · rw [abs_of_neg hneg] at ht
    linarith only [ex,left x (by linarith)]
  · rw [abs_of_nonneg hpos] at ht
    linarith only [ex,right x ht.le]

end SquarePeg.LevelCrossing
