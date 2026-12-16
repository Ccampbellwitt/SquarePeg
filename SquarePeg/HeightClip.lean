import SquarePeg.NormalPhase

/-! Moving endpoint heights into the open interval without creating bad contacts. -/

namespace SquarePeg.Spokes
open Set
open scoped unitInterval

private theorem near_one {S : Set I} (hc : IsClosed S) (hn : (1 : I) ∉ S)
    {m : I} (hm : m < 1) : ∃ b ∈ Ioo m (1 : I), b ∉ S := by
  classical
  by_contra! hall
  have hsub := closure_minimal (show Ioo m 1 ⊆ S from fun b => hall b) hc
  rw [closure_Ioo hm.ne] at hsub
  exact hn (hsub (right_mem_Icc.mpr hm.le))

/-- Clamp into an interior interval. At every remaining bad contact the
clamped value agrees with the original value. -/
theorem height_clip {X : Type*} [MetricSpace X] [CompactSpace X]
    {u : X → I} (hu : Continuous u) {Bad : Set (X × I)} (hb : IsClosed Bad)
    (hn : ∀ x, u x = 0 ∨ u x = 1 → (x,u x) ∉ Bad) :
    ∃ v : X → I, Continuous v ∧ (∀ x, v x ∈ Ioo (0:I) 1) ∧
      ∀ x, (x,v x) ∈ Bad → v x = u x := by
  classical
  let L := Bad ∩ {p : X × I | u p.1 ≤ p.2}
  let H := Bad ∩ {p : X × I | p.2 ≤ u p.1}
  have lo : IsClosed (Prod.snd '' L) :=
    ((hb.inter (isClosed_le (hu.comp continuous_fst) continuous_snd)).isCompact.image
      continuous_snd).isClosed
  have hi : IsClosed (Prod.snd '' H) :=
    ((hb.inter (isClosed_le continuous_snd (hu.comp continuous_fst))).isCompact.image
      continuous_snd).isClosed
  have h0 : (0 : I) ∉ Prod.snd '' L := by
    rintro ⟨⟨x,y⟩,⟨bad,le⟩,eq⟩
    change y = 0 at eq
    subst y
    have e : u x = 0 := le_antisymm le bot_le
    exact hn x (.inl e) (by rw [e]; exact bad)
  have h1 : (1 : I) ∉ Prod.snd '' H := by
    rintro ⟨⟨x,y⟩,⟨bad,le⟩,eq⟩
    change y = 1 at eq
    subst y
    have e : u x = 1 := le_antisymm le_top le
    exact hn x (.inr e) (by rw [e]; exact bad)
  obtain ⟨b,⟨hb0,hb1⟩,bh⟩ := near_one hi h1 zero_lt_one
  obtain ⟨a,⟨ha0,hab⟩,al⟩ : ∃ a ∈ Ioo (0:I) b, a ∉ Prod.snd '' L := by
    by_contra! hall
    have hsub := closure_minimal (show Ioo 0 b ⊆ Prod.snd '' L from fun a => hall a) lo
    rw [closure_Ioo hb0.ne] at hsub
    exact h0 (hsub (left_mem_Icc.mpr hb0.le))
  refine ⟨fun x => max a (min b (u x)), continuous_const.max (continuous_const.min hu),
    fun x => ⟨ha0.trans_le (le_max_left _ _),
      lt_of_le_of_lt (max_le hab.le (min_le_left _ _)) hb1⟩, ?_⟩
  intro x hx
  dsimp only at hx ⊢
  by_cases ha : u x ≤ a
  · rw [min_eq_right (ha.trans hab.le), max_eq_left ha] at hx
    exact (al ⟨(x,a), ⟨hx,ha⟩, rfl⟩).elim
  by_cases h : b ≤ u x
  · rw [min_eq_left h, max_eq_right hab.le] at hx
    exact (bh ⟨(x,b), ⟨hx,h⟩, rfl⟩).elim
  rw [min_eq_right (le_of_not_ge h), max_eq_right (le_of_not_ge ha)]

/-- A strict signed height comparison on an equal-real fiber persists
at some interior parameter of the second-coordinate test. -/
theorem higher_at_interior (C A : I → ℂ) (hC : Continuous C) (hA : Continuous A)
    (sign : ℝ) {e : I} (h : ∀ s, (A s).re = (C e).re → sign * (C e).im < sign * (A s).im) :
    ∃ v ∈ Ioo (0:I) 1, ∀ s, (A s).re = (C v).re → sign * (C v).im < sign * (A s).im := by
  let S := {p : I × I | (A p.1).re = (C p.2).re} ∩
    {p : I × I | sign * (A p.1).im ≤ sign * (C p.2).im}
  have cs : IsClosed S := by
    apply IsClosed.inter
    · apply isClosed_eq <;> fun_prop
    · apply isClosed_le <;> fun_prop
  have hn : e ∉ Prod.snd '' S := by
    rintro ⟨⟨s,t⟩,⟨he,hle⟩,eq⟩
    change t = e at eq
    subst t
    exact not_le.mpr (h s he) hle
  by_contra! missing
  have sub : Ioo (0:I) 1 ⊆ Prod.snd '' S := by
    intro t ht
    obtain ⟨s,he,hle⟩ := missing t ht
    exact ⟨(s,t),⟨he,hle⟩,rfl⟩
  have incl := closure_minimal sub (cs.isCompact.image continuous_snd).isClosed
  rw [closure_Ioo zero_lt_one.ne] at incl
  exact hn (incl ⟨bot_le,le_top⟩)

end SquarePeg.Spokes
