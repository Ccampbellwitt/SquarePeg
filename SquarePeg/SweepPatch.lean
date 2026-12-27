import SquarePeg.LongSweep
import SquarePeg.SkippedTurn
import SquarePeg.RectangleLocation
import SquarePeg.ExteriorTurn

/-!
# Localizing connected families with a longest first side

The turn from AB to BC skips D in the cyclic order A, B, D, C.
Its sign is constant on each connected family. Interior disk contacts
exclude the positive sign and exterior contacts exclude the negative
sign at the second vertex of sufficiently short tuples. Intersecting
the two resulting neighborhoods makes localization uniform in the sign.
-/

noncomputable section
namespace SquarePeg.SweepPatch
open Set Real ChartBundle InvariantFour TurnLabels LongSweep

variable {γ : ℝ → ℂ} {r x η : ℝ}

/-- Move the whole short arc to a prescribed lift of its second vertex. -/
theorem relift_second (D : ChartData γ) {q : Four} (h : Arc γ η q) (e : γ x = q.1.2) :
    ∃ a d c : ℝ, a < x ∧ x < d ∧ d < c ∧ c < a+1 ∧ c-a < η ∧
      q = ((γ a,γ x),(γ d,γ c)) := by
  obtain ⟨a,b,d,c,ab,bd,dc,ca,sz,rfl⟩ := h
  obtain ⟨n,hn⟩ := RhoAlphaConstruction.exists_int_sub_of_apply_eq
    D.cont D.periodic D.inj (show γ b = γ x from e.symm)
  subst x
  refine ⟨a+n,d+n,c+n,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  simp only [D.periodic_int]

theorem arc_mono {e : ℝ} (h : η ≤ e) {q : Four} (hq : Arc γ η q) : Arc γ e q := by
  obtain ⟨a,b,d,c,ab,bd,dc,ca,sz,eq⟩ := hq
  exact ⟨a,b,d,c,ab,bd,dc,ca,sz.trans_le h,eq⟩

/-- Every open parameter interval has a point excluding these skipped turns. -/
private def DenseCut (D : ChartData γ) (P : ℝ → Prop) : Prop :=
  ∀ l h : ℝ, l < h → ∃ y ∈ Ioo l h, ∃ e > (0:ℝ), ∀ a c : ℝ,
    y-e < a → a < y → y < c → c < y+e → ∀ C : ℂ, ¬ P (turn D ((γ a,γ y),(γ c,C)))

private theorem dense_miss (D : ChartData γ) {P : ℝ → Prop} (cut : DenseCut D P)
    {l h : ℝ} (lh : l < h) :
    ∃ y ∈ Ioo l h, ∃ e > (0:ℝ), ∀ q : Four,
      P (SkippedTurn.skip D q) → Arc γ e q → γ y ≠ q.1.2 := by
  obtain ⟨y,hy,e,he,exclude⟩ := cut l h lh
  refine ⟨y,hy,e,he,?_⟩
  intro q hp hq eq
  obtain ⟨a,d,c,ay,yd,dc,_,sz,rfl⟩ := relift_second D hq eq
  exact exclude a c (by linarith) ay (yd.trans dc) (by linarith) (γ d) hp

private theorem patch_of_cut (D : ChartData γ) (t : ℝ) (hr : 0 < r)
    {P : ℝ → Prop} (cut : DenseCut D P) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∃ η > (0:ℝ),
      ∀ S : Set Four, IsConnected S →
      (∀ q ∈ S, P (SkippedTurn.skip D q) ∧ Arc γ η q) →
      (∃ q ∈ S, q.1.2 ∈ γ '' U) → ∀ q ∈ S, Patch γ t r q := by
  obtain ⟨l,hl,e,he,el⟩ := dense_miss D cut (show t-r/2 < t by linarith)
  obtain ⟨h,hh,d,hd,dh⟩ := dense_miss D cut (show t < t+r/2 by linarith)
  let η := min (min e d) (r/2)
  have e₀ : η ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have d₀ : η ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have r₀ : η ≤ r/2 := min_le_right _ _
  refine ⟨Ioo l h,isOpen_Ioo,⟨hl.2,hh.1⟩,η,lt_min (lt_min he hd) (half_pos hr),?_⟩
  rintro S ks hs ⟨q,hq,x,hx,eq⟩
  have cf : Continuous (fun p : Four => p.1.2) := continuous_snd.comp continuous_fst
  have onCurve : ∀ p ∈ S, p.1.2 ∈ range γ := by
    intro p hp
    obtain ⟨a,b,u,c,_,_,_,_,_,ep⟩ := (hs p hp).2
    exact ⟨b,by rw [ep]⟩
  have miss : ∀ p ∈ S, ∀ y ∈ Icc l h, γ y = p.1.2 → y ∈ Ioo l h := by
    intro p hp y hy ey
    obtain ⟨h₁,h₂⟩ := hs p hp
    exact ⟨hy.1.lt_of_ne (fun E => el p h₁ (arc_mono e₀ h₂) ((congrArg γ E).trans ey)),
      hy.2.lt_of_ne (fun E => dh p h₁ (arc_mono d₀ h₂) ((congrArg γ E.symm).trans ey))⟩
  have sub := TipLocalization.capture_by_vertex D ks cf onCurve miss hq
    (Ioo_subset_Icc_self hx) eq
  intro p hp
  obtain ⟨b,hb,eb⟩ := sub hp
  obtain ⟨a,u,c,ab,bu,uc,ca,sz,ep⟩ := relift_second D (hs p hp).2 eb
  exact ⟨a,b,u,c,by linarith only [sz,bu,uc,r₀,hl.1,hb.1],
    by linarith only [sz,ab,r₀,hh.2,hb.2],ab,bu,uc,ca,ep⟩

/-- A single neighborhood and arc threshold work for both skipped turn signs.
One second vertex in the neighborhood localizes every tuple of the family. -/
theorem patch (D : ChartData γ) (t : ℝ) (hr : 0 < r) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∃ η > (0:ℝ),
      ∀ S : Set Four, IsConnected S →
      (∀ q ∈ S, Allowed D q ∧ Arc γ η q) →
      (∃ q ∈ S, q.1.2 ∈ γ '' U) → ∀ q ∈ S, Patch γ t r q := by
  have pos : DenseCut D (fun z => 1/4 ≤ z) := by
    intro l h lh
    obtain ⟨y,hy,ball⟩ := InteriorContacts.dense D lh
    obtain ⟨e,he,cut⟩ := InteriorTurn.cut D ball
    exact ⟨y,hy,e,he,fun a c h₁ h₂ h₃ h₄ C => (cut a c h₁ h₂ h₃ h₄ C).not_le⟩
  have neg : DenseCut D (fun z => z ≤ -(1/4)) := by
    intro l h lh
    obtain ⟨y,hy,ball⟩ := InteriorContacts.dense_exterior D lh
    obtain ⟨e,he,cut⟩ := ExteriorTurn.cut D ball
    exact ⟨y,hy,e,he,fun a c h₁ h₂ h₃ h₄ C => (cut a c h₁ h₂ h₃ h₄ C).not_le⟩
  obtain ⟨U,ou,tu,e,he,hu⟩ := patch_of_cut D t hr pos
  obtain ⟨V,ov,tv,f,hf,hv⟩ := patch_of_cut D t hr neg
  refine ⟨U ∩ V,ou.inter ov,⟨tu,tv⟩,min e f,lt_min he hf,?_⟩
  rintro S ks hs ⟨q,hq,x,hx,eq⟩
  rcases SkippedTurn.dichotomy D ks (fun p hp =>
    ⟨(hs p hp).1.1,(hs p hp).1.2.1,(hs p hp).1.2.2.2⟩) with h | h
  · exact hu S ks (fun p hp => ⟨h p hp,arc_mono (min_le_left _ _) (hs p hp).2⟩)
      ⟨q,hq,x,hx.1,eq⟩
  · exact hv S ks (fun p hp => ⟨h p hp,arc_mono (min_le_right _ _) (hs p hp).2⟩)
      ⟨q,hq,x,hx.2,eq⟩

end SquarePeg.SweepPatch
