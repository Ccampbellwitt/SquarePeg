import SquarePeg.ExchangeIntersection

/-! An inversion-equivariant family cannot pass between opposite open semicircles. -/

namespace SquarePeg.Exchange

open Set

variable {Y : Type*} [TopologicalSpace Y]

private def OddLift (s : Y → Y) (f : Y → Circle) : Prop :=
  ∃ g : Y → ℝ, Continuous g ∧ (∀ y, Circle.exp (g y) = f y) ∧ ∀ y, g (s y) = -g y

private theorem oddLift_arg {s : Y → Y} {f : Y → Circle} (hf : Continuous f)
    (hr : ∀ y, f (s y) = (f y)⁻¹) (h : ∀ y, (f y : ℂ) ∈ Complex.slitPlane) :
    OddLift s f := by
  refine ⟨fun y => Complex.arg (f y : ℂ), ?_, fun y => Circle.exp_arg _, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact ContinuousAt.comp' (f := fun t => (f t : ℂ)) (x := y)
      (Complex.continuousAt_arg (h y)) (continuous_subtype_val.comp hf).continuousAt
  · intro y
    dsimp only
    rw [hr, Circle.coe_inv_eq_conj, Complex.arg_conj, if_neg (Complex.slitPlane_arg_ne_pi (h y))]

private theorem oddLift_iff {s : Y → Y} {f g : Y → Circle}
    (h : OddLift s (fun y => g y / f y)) : OddLift s f ↔ OddLift s g := by
  obtain ⟨l,hl,he,ho⟩ := h
  constructor
  · rintro ⟨a,ha,ea,oa⟩
    refine ⟨fun y => l y + a y, hl.add ha, ?_, ?_⟩
    · intro y
      rw [Circle.exp_add, he, ea, div_mul_cancel]
    · intro y
      dsimp only
      rw [ho, oa, neg_add]
  · rintro ⟨a,ha,ea,oa⟩
    refine ⟨fun y => a y - l y, ha.sub hl, ?_, ?_⟩
    · intro y
      rw [Circle.exp_sub, ea, he, div_div_cancel]
    · intro y
      dsimp only
      rw [ho, oa, neg_sub_neg, neg_sub]

/-- Existence of an odd lift is locally constant by a uniform branch of the
quotient phase. An odd lift must vanish somewhere by exchange equalization. -/
theorem no_odd_homotopy {T Y : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    [TopologicalSpace Y] [ConnectedSpace Y] [CompactSpace Y]
    (s : Y → Y) (hs : Continuous s) (hi : Function.Involutive s)
    (F : T × Y → Circle) (hf : Continuous F)
    (hr : ∀ t y, F (t,s y) = (F (t,y))⁻¹) (a b : T)
    (ha : ∀ y, (F (a,y) : ℂ).re < 0) (hb : ∀ y, 0 < (F (b,y) : ℂ).re) : False := by
  let S := {t : T | OddLift s (fun y => F (t,y))}
  have local_eq (t : T) : ∃ U : Set T, IsOpen U ∧ t ∈ U ∧
      ∀ u ∈ U, (t ∈ S ↔ u ∈ S) := by
    let Q := fun p : T × Y => F p / F (t,p.2)
    have hQ : Continuous Q := hf.div' (hf.comp (continuous_const.prodMk continuous_snd))
    let V := {p : T × Y | (Q p : ℂ) ∈ Complex.slitPlane}
    have hV : IsOpen V :=
      Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp hQ)
    have hsub : ({t} : Set T) ×ˢ (univ : Set Y) ⊆ V := by
      rintro ⟨u,y⟩ ⟨hu, _⟩
      have he : u = t := hu
      subst u
      change ((F (t,y) / F (t,y) : Circle) : ℂ) ∈ Complex.slitPlane
      rw [div_self', Circle.coe_one]
      exact Complex.one_mem_slitPlane
    obtain ⟨U, W, ho, _, ht, hw, hinc⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hV hsub
    refine ⟨U, ho, ht (mem_singleton t), ?_⟩
    intro u hu
    have hc : Continuous (fun y => Q (u,y)) := hQ.comp (continuous_const.prodMk continuous_id)
    apply oddLift_iff
    apply oddLift_arg hc
    · intro y
      unfold Q
      rw [hr, hr, inv_div, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    · exact fun y => hinc (show (u,y) ∈ U ×ˢ W from ⟨hu, hw (mem_univ y)⟩)
  have hcl : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨U, ho, hu, he⟩ := local_eq t
      exact ⟨U, fun s hs h => ht ((he s hs).mpr h), ho, hu⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      obtain ⟨U, ho, hu, he⟩ := local_eq t
      exact ⟨U, fun u hu => (he u hu).mp ht, ho, hu⟩
  have hmem : b ∈ S :=
    oddLift_arg (hf.comp (continuous_const.prodMk continuous_id)) (hr b) (fun y => Or.inl (hb y))
  have hma : a ∈ S := hcl.eq_univ ⟨b,hmem⟩ ▸ mem_univ a
  obtain ⟨g,hg,he,ho⟩ := hma
  obtain ⟨y,hy⟩ := equalize s hs hi hg
  have hz : g y = 0 := by linarith [ho y]
  have h := ha y
  dsimp only at he
  rw [← he, hz, Circle.exp_zero, Circle.coe_one, Complex.one_re] at h
  exact (not_lt_of_ge zero_le_one) h

end SquarePeg.Exchange
