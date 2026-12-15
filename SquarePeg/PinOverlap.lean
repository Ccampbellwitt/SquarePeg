import SquarePeg.CornerExchange

/-! Two opposite incident arcs cannot both map into a single incoming
arc under the same injective similarity fixing their common endpoint. -/

namespace SquarePeg.Exchange
open Set

private theorem arc_fill {γ : ℝ → ℂ} (hc : Continuous γ) {l p : ℝ}
    (hi : InjOn γ (Icc l p)) {S : Set ℂ} (hs : IsPreconnected S)
    (sub : S ⊆ γ '' Icc l p) (hp : γ p ∈ S)
    {a t : ℝ} (ha : γ a ∈ S) (hl : l ≤ a) (hat : a ≤ t) (ht : t ≤ p) :
    γ t ∈ S := by
  have cover : S ⊆ γ '' Icc l t ∪ γ '' Icc t p := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := sub hz
    rcases le_total x t with h | h
    · exact Or.inl ⟨x,⟨hx.1,h⟩,rfl⟩
    · exact Or.inr ⟨x,⟨h,hx.2⟩,rfl⟩
  obtain ⟨z,hz,⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩ :=
    isPreconnected_closed_iff.mp hs _ _
      (isCompact_Icc.image hc).isClosed (isCompact_Icc.image hc).isClosed cover
      ⟨γ a,ha,a,⟨hl,hat⟩,rfl⟩ ⟨γ p,hp,p,⟨ht,le_rfl⟩,rfl⟩
  have he : x = y := hi ⟨hx.1,hx.2.trans ht⟩
    ⟨(hl.trans hat).trans hy.1,hy.2⟩ (hxz.trans hyz.symm)
  have he' : t = x := le_antisymm (he.symm ▸ hy.1) hx.2
  rwa [he',hxz]

/-- In a lifted chart about p, a G contact with the right angle before
both endpoints and an H contact with the right angle between them
cannot persist on every outgoing and incoming chord respectively. -/
theorem pin_overlap (γ : ℝ → ℂ) (hc : Continuous γ) (l d p r : ℝ)
    (hd : l ≤ d) (hl : d < p) (hr : p < r) (hi : InjOn γ (Icc l r))
    (hG : ∀ y ∈ Ioc p r, ∃ a ∈ Ico l p,
      γ a = γ p + ((1 + Complex.I) / 2) * (γ y - γ p))
    (hH : ∀ x ∈ Ico d p, ∃ q ∈ Ioo x p,
      γ q = γ x + ((1 - Complex.I) / 2) * (γ p - γ x)) : False := by
  let f := fun x => γ p + ((1 + Complex.I) / 2) * (γ x - γ p)
  have hf : Continuous f := by unfold f; fun_prop
  have fp : f p = γ p := by simp [f]
  have hh (x : ℝ) (hx : x ∈ Ico d p) : ∃ q ∈ Ico l p, γ q = f x := by
    obtain ⟨q,hq,he⟩ := hH x hx
    refine ⟨q,⟨(hd.trans hx.1).trans hq.1.le,hq.2⟩,?_⟩
    rw [he]
    unfold f
    ring
  have sub : f '' Icc d r ⊆ γ '' Icc l p := by
    rintro _ ⟨x,hx,rfl⟩
    rcases lt_trichotomy x p with h | rfl | h
    · obtain ⟨q,hq,he⟩ := hh x ⟨hx.1,h⟩
      exact ⟨q,⟨hq.1,hq.2.le⟩,he⟩
    · exact ⟨x,⟨hd.trans hl.le,le_rfl⟩,fp.symm⟩
    · obtain ⟨a,ha,he⟩ := hG x ⟨h,hx.2⟩
      exact ⟨a,⟨ha.1,ha.2.le⟩,he⟩
  obtain ⟨a,ha,ea⟩ := hh d ⟨le_rfl,hl⟩
  obtain ⟨b,hb,eb⟩ := hG r ⟨hr,le_rfl⟩
  let t := max a b
  have ht : t < p := max_lt ha.2 hb.2
  have hil : InjOn γ (Icc l p) := hi.mono (Icc_subset_Icc_right hr.le)
  obtain ⟨x,hx,ex⟩ : γ t ∈ f '' Icc d p :=
    arc_fill hc hil (isPreconnected_Icc.image f hf.continuousOn)
      ((image_mono (Icc_subset_Icc_right hr.le)).trans sub)
      ⟨p,⟨hl.le,le_rfl⟩,fp⟩ ⟨d,⟨le_rfl,hl.le⟩,ea.symm⟩ ha.1 (le_max_left _ _) ht.le
  obtain ⟨y,hy,ey⟩ : γ t ∈ f '' Icc p r :=
    arc_fill hc hil (isPreconnected_Icc.image f hf.continuousOn)
      ((image_mono (Icc_subset_Icc_left hl.le)).trans sub)
      ⟨p,⟨le_rfl,hr.le⟩,fp⟩ ⟨r,⟨hr.le,le_rfl⟩,eb.symm⟩ hb.1 (le_max_right _ _) ht.le
  have hn : (1 + Complex.I) / 2 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have hxy : γ x = γ y := sub_left_inj.mp
    (mul_left_cancel₀ hn (add_left_cancel (ex.trans ey.symm)))
  have eq : x = y := hi ⟨hd.trans hx.1,hx.2.trans hr.le⟩ ⟨(hd.trans hl.le).trans hy.1,hy.2⟩ hxy
  have xp : x = p := le_antisymm hx.2 (eq.symm ▸ hy.1)
  rw [xp,fp] at ex
  exact ht.ne (hil ⟨ha.1.trans (le_max_left _ _),ht.le⟩ ⟨hd.trans hl.le,le_rfl⟩ ex.symm)

end SquarePeg.Exchange
