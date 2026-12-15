import SquarePeg.PhaseLocalization
import SquarePeg.AlignedIncidence

/-!
A moving angular test on actual contacts of a continuously varying planar
path. The test point may depend on the contact time as well as the path.
-/

noncomputable section

namespace SquarePeg.AlignedIncidence

open RelativePhase

variable {X T : Type*} [MetricSpace X] [CompactSpace X]
  [MetricSpace T] [CompactSpace T] [ConnectedSpace T]

/-- A single connected component of the incidence relation covers
the entire compact connected family of reference points. -/
theorem moving_family (φ : ℂ → ℂ) (hc : Continuous φ) (hi : Function.Injective φ)
    {A H : X → ℂ} (ha : Continuous A) (hh : Continuous H)
    (a1 : ∀ x, 1 ≤ ‖φ (A x)‖) (h1 : ∀ x, 1 ≤ ‖φ (H x)‖)
    {Z : Set X} (hz : IsClosed Z) (hfix : ∀ z ∈ Z, H z = A z)
    (he : Essential Z (fun x => bearing (φ (H x)) / bearing (φ (A x))))
    (p : T × X → ℂ) (hp : Continuous p) (hpi : ∀ y, ‖φ (p y)‖ < 1)
    (ξ : Circle) (hξ : ξ ≠ 1) :
    ∃ C : Set (T × X), IsCompact C ∧ IsConnected C ∧
      (∀ y ∈ C, bearing (H y.2 - p y) / bearing (A y.2 - p y) = ξ) ∧
      ∀ t : T, ∃ x : X, (t,x) ∈ C := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  have hess := moving_essential φ hc hi ha hh
    (hp.comp (continuous_const (y := t) |>.prodMk continuous_id)) a1 h1
    (fun x => hpi (t,x)) hfix he
  have sep (f : X → ℂ) (hf : ∀ x, 1 ≤ ‖φ (f x)‖) (y : T × X) : f y.2 ≠ p y :=
    fun e => not_le_of_gt (hpi y) (e ▸ hf y.2)
  have hf := continuous_phase (ha.comp (continuous_snd (X := T)))
    (hh.comp continuous_snd) hp (sep A a1) (sep H h1)
  exact spanning_level (a := t) hz hf hess
    (fun y hy => by simp [phase, hfix _ hy]) ξ hξ

/-- When the final chart phase has no relative lift, a prescribed physical
angle is attained at a genuine boundary return. For a nonidentity target
the return differs from the starting point. -/
theorem moving_contact (φ : ℂ → ℂ) (hc : Continuous φ) (hi : Function.Injective φ)
    (P : unitInterval × X → ℂ) (hp : Continuous P)
    (h0 : ∀ x, ‖φ (P (0,x))‖ = 1) (h1 : ∀ x, 1 ≤ ‖φ (P (1,x))‖)
    (Z : Set X) (hz : ∀ t, ∀ z ∈ Z, P (t,z) = P (0,z))
    (he : Essential Z (fun x => bearing (φ (P (1,x))) / bearing (φ (P (0,x)))))
    (p : T × (unitInterval × X) → ℂ) (hpc : Continuous p) (hpi : ∀ y, ‖φ (p y)‖ < 1)
    (ξ : Circle) (hξ : ξ ≠ 1) :
    ∃ C : Set (T × (unitInterval × X)), IsCompact C ∧ IsConnected C ∧
      (∀ y ∈ C, ‖φ (P y.2)‖ = 1 ∧ P y.2 ≠ P (0,y.2.2) ∧
        bearing (P y.2 - p y) / bearing (P (0,y.2.2) - p y) = ξ) ∧
      ∀ t : T, ∃ x : unitInterval × X, (t,x) ∈ C := by
  let A := fun y : unitInterval × X => P (0,y.2)
  let E := {y | 1 ≤ ‖φ (P y)‖}
  let D := {y | ‖φ (P y)‖ ≤ 1}
  have hE : IsClosed E := isClosed_le continuous_const (hc.comp hp).norm
  have hD : IsClosed D := isClosed_le (hc.comp hp).norm continuous_const
  have ha : Continuous A := hp.comp (continuous_const.prodMk continuous_snd)
  let G := fun y => bearing (φ (P y)) / bearing (φ (A y))
  have hg : ContinuousOn G E := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hval : Continuous (fun y : E => y.val) := continuous_subtype_val
    apply Continuous.div'
    · exact continuous_bearing ((hc.comp hp).comp hval)
        (fun y => norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one y.property))
    · exact continuous_bearing ((hc.comp ha).comp hval)
        (fun y => norm_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (h0 y.val.2).symm))
  have hcontact := contact_pasting he hE hD (fun y => le_total 1 ‖φ (P y)‖) G hg
    (fun x => ⟨(h0 x).ge, by simp [G, A]⟩) (fun x => ⟨h1 x, rfl⟩)
    (fun t z h => ⟨by change 1 ≤ ‖φ (P (t,z))‖; rw [hz t z h, h0 z],
      by simp [G, A, hz t z h]⟩)
  letI : CompactSpace ↥(E ∩ D) := isCompact_iff_compactSpace.mp (hE.inter hD).isCompact
  have hv : Continuous (fun y : ↥(E ∩ D) => y.val) := continuous_subtype_val
  let j := fun y : T × ↥(E ∩ D) => (y.1, y.2.val)
  have hj : Continuous j := continuous_fst.prodMk (hv.comp continuous_snd)
  obtain ⟨C,hk,hn,heq,hs⟩ := moving_family φ hc hi (ha.comp hv) (hp.comp hv)
    (fun y => (h0 y.val.2).ge) (fun y => y.property.1)
    isClosed_empty (fun _ h => h.elim) hcontact (p ∘ j) (hpc.comp hj)
    (fun y => hpi (j y)) ξ hξ
  refine ⟨j '' C, hk.image hj, hn.image j hj.continuousOn, ?_, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    have h := heq y hy
    refine ⟨le_antisymm y.2.property.2 y.2.property.1, ?_, h⟩
    intro eq
    change bearing (P (j y).2 - p (j y)) / bearing (P (0,(j y).2.2) - p (j y)) = ξ at h
    rw [eq, div_self'] at h
    exact hξ h.symm
  · intro t
    obtain ⟨x,hx⟩ := hs t
    exact ⟨x.val, (t,x), hx, rfl⟩

end SquarePeg.AlignedIncidence
