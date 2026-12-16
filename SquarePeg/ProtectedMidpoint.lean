import SquarePeg.OffsetRay
import Mathlib.Tactic.LinearCombination

/-!
# Protected midpoint mismatch

A square is encoded by a centre and a nonzero radius vector. A
positive-length equal perpendicular chord pair is such a square
exactly when the centres agree. On a compact positive-scale slice
of the entire chord band, square exclusion gives a uniform
strict lower bound on the normalized midpoint mismatch.
-/

noncomputable section
namespace SquarePeg.Exchange
open Set

def HasCenteredSquare (G : Set ℂ) : Prop :=
  ∃ o v : ℂ, v ≠ 0 ∧ o + v ∈ G ∧ o + Complex.I * v ∈ G ∧
    o - v ∈ G ∧ o - Complex.I * v ∈ G

theorem square_of_centered_diagonals {G : Set ℂ} {Q C M B : ℂ}
    (hQ : Q ∈ G) (hC : C ∈ G) (hM : M ∈ G) (hB : B ∈ G)
    (nz : M - Q ≠ 0) (per : B - C = Complex.I * (M - Q))
    (mid : B + C = M + Q) : HasCenteredSquare G := by
  let o := (M + Q) / 2
  let v := (M - Q) / 2
  have hv : v ≠ 0 := div_ne_zero nz (by norm_num)
  have hm : o + v = M := by dsimp [o,v]; ring
  have hq : o - v = Q := by dsimp [o,v]; ring
  have hb : o + Complex.I * v = B := by
    dsimp [o,v]
    linear_combination -(1/2 : ℂ) * mid - (1/2 : ℂ) * per
  have hc : o - Complex.I * v = C := by
    dsimp [o,v]
    linear_combination -(1/2 : ℂ) * mid + (1/2 : ℂ) * per
  exact ⟨o,v,hv,hm.symm ▸ hM,hb.symm ▸ hB,hq.symm ▸ hQ,hc.symm ▸ hC⟩

/-- Every pair in the whole band with the stated physical constraints,
without fixing any one carrier. -/
def protectedPairs (γ : Circle → ℂ) (δ : ℝ) : Set (Band × Band) :=
  {p | δ ≤ ‖vector γ p.1‖ ∧ vector γ p.2 = Complex.I * vector γ p.1}

theorem protectedPairs_compact {γ : Circle → ℂ} (hγ : Continuous γ) (δ : ℝ) :
    IsCompact (protectedPairs γ δ) := by
  have h₁ : Continuous (fun p : Band × Band => vector γ p.1) :=
    (vector_cont hγ).comp continuous_fst
  have h₂ : Continuous (fun p : Band × Band => vector γ p.2) :=
    (vector_cont hγ).comp continuous_snd
  exact ((isClosed_le (continuous_const (y := δ)) h₁.norm).inter
    (isClosed_eq h₂ (continuous_const.mul h₁))).isCompact

theorem protected_vector_ne {γ : Circle → ℂ} {δ : ℝ}
    (hδ : 0 < δ) {p : Band × Band} (hp : p ∈ protectedPairs γ δ) :
    vector γ p.1 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le hδ hp.1)

theorem square_of_protected_offset_zero {γ : Circle → ℂ} {δ : ℝ}
    (hδ : 0 < δ) {p : Band × Band} (hp : p ∈ protectedPairs γ δ)
    (hz : offset γ p = 0) : HasCenteredSquare (range γ) := by
  have hn := protected_vector_ne hδ hp
  have hd : twiceMid γ p.2 = twiceMid γ p.1 := by
    apply sub_eq_zero.mp
    have h := (div_eq_iff hn).mp hz
    simpa only [zero_mul] using h
  exact square_of_centered_diagonals
    (Q := γ (endpoint (flip p.1))) (M := γ (endpoint p.1))
    (C := γ (endpoint (flip p.2))) (B := γ (endpoint p.2))
    ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ hn hp.2 hd

/-- Compactness makes a positive length floor different from a
merely nonzero length at each stage of an approximating sequence. -/
theorem protected_offset_gap {γ : Circle → ℂ} (hγ : Continuous γ)
    {δ : ℝ} (hδ : 0 < δ) (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ protectedPairs γ δ, η ≤ ‖offset γ p‖ := by
  let D := protectedPairs γ δ
  by_cases hD : D.Nonempty
  · have ht : Continuous (twiceMid γ) :=
      (hγ.comp continuous_endpoint).add
        (hγ.comp (continuous_endpoint.comp continuous_flip))
    have hcont : ContinuousOn (offset γ) D :=
      ((ht.comp continuous_snd).sub (ht.comp continuous_fst)).continuousOn.div
        ((vector_cont hγ).comp continuous_fst).continuousOn
        (fun _ hp => protected_vector_ne hδ hp)
    obtain ⟨a,ha,hmin⟩ := (protectedPairs_compact hγ δ).exists_isMinOn hD hcont.norm
    have hpos : 0 < ‖offset γ a‖ :=
      norm_pos_iff.mpr (fun hz => miss (square_of_protected_offset_zero hδ ha hz))
    exact ⟨_,hpos,fun _ hp => hmin hp⟩
  · exact ⟨1,zero_lt_one,fun p hp => (hD ⟨p,hp⟩).elim⟩

/-- An arbitrarily small mismatch on one protected scale slice forces
an actual positive-radius square. The geometric supply of such pairs
for every Jordan curve is NOT asserted here. -/
theorem square_of_protected_small_offsets {γ : Circle → ℂ} (hγ : Continuous γ)
    {δ : ℝ} (hδ : 0 < δ)
    (approx : ∀ η : ℝ, 0 < η →
      ∃ p ∈ protectedPairs γ δ, ‖offset γ p‖ < η) :
    HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨η,hη,hbound⟩ := protected_offset_gap hγ hδ miss
  obtain ⟨p,hp,hs⟩ := approx η hη
  exact (not_lt_of_ge (hbound p hp)) hs

end SquarePeg.Exchange
