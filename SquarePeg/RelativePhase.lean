import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.Clopen

/-! Relative essentiality and moving circle phases. All real lifts use radians. -/

namespace SquarePeg.RelativePhase

open Set

def Essential {X : Type*} [TopologicalSpace X] (Z : Set X) (F : X → Circle) : Prop :=
  ¬ ∃ l : X → ℝ, Continuous l ∧ (∀ x, Circle.exp (l x) = F x) ∧ ∀ z ∈ Z, l z = 0

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
  {Z : Set X} {F G : X → Circle}

private theorem coe_cont (h : Continuous F) :
    Continuous (fun x => (F x : ℂ)) := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact hc.comp h

private theorem arg_cont (h : Continuous F)
    (hs : ∀ x, (F x : ℂ) ∈ Complex.slitPlane) :
    Continuous (fun x => Complex.arg (F x : ℂ)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ContinuousAt.comp' (f := fun t => (F t : ℂ)) (x := x)
    (Complex.continuousAt_arg (hs x)) (coe_cont h).continuousAt

/-- Adding a continuous phase correction vanishing on the collapse locus
preserves the existence or nonexistence of a relative lift. -/
theorem essential_iff_of_correction {l : X → ℝ} (hl : Continuous l)
    (he : ∀ x, Circle.exp (l x) = G x / F x) (hz : ∀ z ∈ Z, l z = 0) :
    Essential Z F ↔ Essential Z G := by
  unfold Essential
  apply not_congr
  constructor
  · rintro ⟨f, hc, hf, hfz⟩
    refine ⟨fun x => l x + f x, hl.add hc, ?_, ?_⟩
    · intro x
      rw [Circle.exp_add, he, hf, div_mul_cancel]
    · intro z h
      simp only [hz z h, hfz z h, add_zero]
  · rintro ⟨g, hc, hg, hgz⟩
    refine ⟨fun x => g x - l x, hc.sub hl, ?_, ?_⟩
    · intro x
      rw [Circle.exp_sub, hg, he, div_div_cancel]
    · intro z h
      simp only [hgz z h, hz z h, sub_zero]

/-- Cutting at a nonidentity target gives a real lift on its complement
whose value is zero simultaneously on all of the fixed locus. -/
theorem lift_off {H : X → Circle} (hH : Continuous H)
    (hfix : ∀ y ∈ Z, H y = 1) (u : Circle) (hu : u ≠ 1) :
    ∃ f : X → ℝ, ContinuousOn f {y | H y = u}ᶜ ∧
      (∀ y ∉ {y | H y = u}, Circle.exp (f y) = H y) ∧
      ∀ y ∈ Z, y ∉ {y | H y = u} ∧ f y = 0 := by
  let B := {y | H y = u}
  let c := Circle.exp Real.pi / u
  let f := fun y => Complex.arg ((H y * c : Circle) : ℂ) - Complex.arg (c : ℂ)
  have hf : ContinuousOn f Bᶜ := by
    have hval : Continuous (fun v : Circle => (v : ℂ)) := continuous_subtype_val
    have hc := hval.comp (hH.mul (continuous_const (y := c)))
    apply ContinuousOn.sub _ continuousOn_const
    intro y hy
    apply (ContinuousAt.comp' (f := fun z => ((H z * c : Circle) : ℂ)) (x := y)
      (Complex.continuousAt_arg _) hc.continuousAt).continuousWithinAt
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_,Circle.coe_ne_zero _⟩
    intro harg
    have eq := Circle.exp_arg (H y * c)
    rw [harg] at eq
    apply hy
    change H y = u
    apply mul_right_cancel (b := c)
    rw [← eq]
    dsimp [c]
    rw [mul_comm,div_mul_cancel]
  have hg (y : X) (_ : y ∉ B) : Circle.exp (f y) = H y := by
    unfold f
    rw [Circle.exp_sub,Circle.exp_arg,Circle.exp_arg,mul_div_cancel_right]
  have hz' (y : X) (hy : y ∈ Z) : y ∉ B ∧ f y = 0 := by
    refine ⟨fun h => hu ((show H y = u from h).symm.trans (hfix y hy)),?_⟩
    simp [f,hfix y hy]
  exact ⟨f,hf,hg,hz'⟩

theorem hit (hF : Essential Z F) (hc : Continuous F)
    (hz : ∀ z ∈ Z, F z = 1) (u : Circle) (hu : u ≠ 1) : ∃ x, F x = u := by
  by_contra! h
  obtain ⟨f,hf,he,hz'⟩ := lift_off hc hz u hu
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hf x (h x)).continuousAt
      ((isClosed_eq hc (continuous_const (y := u))).isOpen_compl.mem_nhds (h x))
  exact hF ⟨f,hcont,
    fun x => he x (h x),fun z h => (hz' z h).2⟩

/-- The relative class is constant over a connected parameter space.
Compactness of X gives a single branch of the quotient phase on a
neighborhood of each slice. -/
theorem essential_homotopy [CompactSpace X] [PreconnectedSpace T]
    (hF : Essential Z F) (H : T × X → Circle) (hH : Continuous H)
    (a b : T) (ha : ∀ x, H (a,x) = F x) (hb : ∀ x, H (b,x) = G x)
    (hrel : ∀ t, ∀ z ∈ Z, H (t,z) = F z) : Essential Z G := by
  let S := {t : T | Essential Z (fun x => H (t,x))}
  have local_eq (t : T) : ∃ U : Set T, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, (t ∈ S ↔ s ∈ S) := by
    let Q := fun p : T × X => H p / H (t,p.2)
    have hQ : Continuous Q :=
      hH.div' (hH.comp (continuous_const.prodMk continuous_snd))
    let V := {p : T × X | (Q p : ℂ) ∈ Complex.slitPlane}
    have hV : IsOpen V := Complex.isOpen_slitPlane.preimage (coe_cont hQ)
    have hsub : ({t} : Set T) ×ˢ (univ : Set X) ⊆ V := by
      rintro ⟨s,x⟩ ⟨hs, _⟩
      have he : s = t := hs
      subst s
      change ((H (t,x) / H (t,x) : Circle) : ℂ) ∈ Complex.slitPlane
      rw [div_self', Circle.coe_one]
      exact Complex.one_mem_slitPlane
    obtain ⟨U, W, ho, _, ht, hw, hi⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hV hsub
    refine ⟨U, ho, ht (mem_singleton t), ?_⟩
    intro s hs
    have hc : Continuous (fun x => Q (s,x)) :=
      hQ.comp (continuous_const.prodMk continuous_id)
    have hsl : ∀ x, (Q (s,x) : ℂ) ∈ Complex.slitPlane :=
      fun x => hi (show (s,x) ∈ U ×ˢ W from ⟨hs, hw (mem_univ x)⟩)
    apply essential_iff_of_correction (arg_cont hc hsl)
    · exact fun x => Circle.exp_arg (Q (s,x))
    · intro z hz
      change Complex.arg ((H (s,z) / H (t,z) : Circle) : ℂ) = 0
      rw [hrel s z hz, hrel t z hz, div_self', Circle.coe_one, Complex.arg_one]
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
      exact ⟨U, fun s hs => (he s hs).mp ht, ho, hu⟩
  have hmem : a ∈ S := by
    change Essential Z (fun x => H (a,x))
    rw [funext ha]
    exact hF
  have hbm : b ∈ S := by
    rw [hcl.eq_univ ⟨a, hmem⟩]
    exact mem_univ b
  change Essential Z (fun x => H (b,x)) at hbm
  rwa [funext hb] at hbm

/-- A moving reference cannot remove any nontrivial target phase. -/
theorem hit_of_homotopy [CompactSpace X] [PreconnectedSpace T]
    (hF : Essential Z F) (hZ : ∀ z ∈ Z, F z = 1)
    (H : T × X → Circle) (hH : Continuous H) (a b : T)
    (ha : ∀ x, H (a,x) = F x) (hb : ∀ x, H (b,x) = G x)
    (hrel : ∀ t, ∀ z ∈ Z, H (t,z) = F z)
    (u : Circle) (hu : u ≠ 1) : ∃ x, G x = u := by
  have hc : Continuous (fun x => H (b,x)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  rw [funext hb] at hc
  exact hit (essential_homotopy hF H hH a b ha hb hrel) hc
    (fun z hz => (hb z).symm.trans ((hrel b z hz).trans (hZ z hz))) u hu

end SquarePeg.RelativePhase
