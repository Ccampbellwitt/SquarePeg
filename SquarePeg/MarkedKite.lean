import Mathlib
import SquarePeg.ExchangeChord

/-!
# C4 marked kite constraints and projected exchange sweeps

The geometry-to-parameter projection and existence of marked continua
are separate obligations. The results below apply to any connected
sweep with the stated end incidences, not only paths.
-/

namespace SquarePeg.MarkedKite

open Set
open SquarePeg.Exchange

/-- A continuous chord projection of an end-spanning continuum must
attain the exact carrier length on the original continuum. -/
theorem projected_sweep_attains {X : Type*} [TopologicalSpace X]
    {γ : Circle → ℂ} {e : ℝ} {K : Set Band} {S : Set X} {f : X → Band}
    (he : 0 < e) (hk : Carrier K)
    (hK : ∀ p ∈ K, chordLength γ p = e)
    (hS : IsConnected S) (hf : ContinuousOn f S)
    (h0 : ∃ u : Circle, (0,u) ∈ f '' S)
    (h1 : ∃ v : Circle, (1,v) ∈ f '' S) :
    ∃ x ∈ S, chordLength γ (f x) = e := by
  have ho : ∀ z : Circle, (0,z) ∉ K := by
    intro z hz
    have h := hK (0,z) hz
    rw [chordLength_zero] at h
    linarith
  obtain ⟨u,hu⟩ := h0
  obtain ⟨v,hv⟩ := h1
  obtain ⟨p,hp,hpk⟩ := sweep_meets_carrier hk ho (hS.image f hf) hu hv
  obtain ⟨x,hx,rfl⟩ := hp
  exact ⟨x,hx,hK _ hpk⟩

/-- Strictly subcritical chord lengths forbid an end-to-end projection. -/
theorem subcritical_no_sweep {X : Type*} [TopologicalSpace X]
    {γ : Circle → ℂ} {e : ℝ} {K : Set Band} {S : Set X} {f : X → Band}
    (he : 0 < e) (hk : Carrier K)
    (hK : ∀ p ∈ K, chordLength γ p = e)
    (hS : IsConnected S) (hf : ContinuousOn f S)
    (hsmall : ∀ x ∈ S, chordLength γ (f x) < e)
    (h0 : ∃ u : Circle, (0,u) ∈ f '' S)
    (h1 : ∃ v : Circle, (1,v) ∈ f '' S) : False := by
  obtain ⟨x,hx,hex⟩ := projected_sweep_attains he hk hK hS hf h0 h1
  exact (ne_of_lt (hsmall x hx)) hex

/-- Squared-length deficit for an inward diagonal contact
X=(t L,t L), with A=(0,0), B=(L,0), C=(0,L). -/
theorem kite_square_identity (L t : ℝ) :
    L^2 - ((L*(1-t))^2+(L*t)^2) = 2*L^2*t*(1-t) := by ring

/-- Equivalent factorization in terms of AX=a and AQ=b, given b²=2L². -/
theorem kite_diagonal_identity (L b t : ℝ) (hb : b^2 = 2*L^2) :
    L^2 - ((L*(1-t))^2+(L*t)^2) = (t*b)*(b-t*b) := by
  calc
    L^2 - ((L*(1-t))^2+(L*t)^2) = 2*L^2*t*(1-t) :=
      kite_square_identity L t
    _ = b^2*t*(1-t) := by rw [hb]
    _ = (t*b)*(b-t*b) := by ring

/-- Positive clearance from A and Q gives a uniform strict scale gap.
Here a=AX, b= AQ, s=BX=XC, and D bounds L above. -/
theorem protected_kite_gap (L s a b D ρ : ℝ)
    (hL : 0 ≤ L) (hs : 0 ≤ s) (hD : L ≤ D)
    (hρ : 0 < ρ) (ha : ρ ≤ a) (hb : ρ ≤ b-a)
    (h : L^2-s^2 = a*(b-a)) :
    ρ^2 ≤ 2*D*(L-s) := by
  have h1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ b-a by linarith)
  have h2 := mul_le_mul_of_nonneg_left hb hρ.le
  have hprod : ρ^2 ≤ L^2-s^2 := by nlinarith only [h,h1,h2]
  have hle : s ≤ L := by
    by_contra hn
    have hlt : L < s := lt_of_not_ge hn
    have hm := mul_pos (sub_pos.mpr hlt) (show 0 < s+L by linarith)
    nlinarith only [hprod,hm,sq_nonneg ρ]
  have h3 := mul_le_mul_of_nonneg_right
    (show L+s ≤ 2*D by linarith) (sub_nonneg.mpr hle)
  nlinarith only [hprod,h3]

/-- At a collinear midpoint, the three genuine chords from X have
squared length L²/2. Below the threshold they are subcritical. -/
theorem midpoint_subcritical (L e : ℝ) (h : L^2 < 2*e^2) :
    (L/2)^2 + (L/2)^2 < e^2 := by nlinarith only [h]

/-- A collapse at one of the four original forward gaps has two
induced collapse labels in the midpoint triangles XAB and XCA.
Labels are zero-based, in the cyclic order of each triangle. -/
def midpointFace (i : Fin 4) : Fin 3 × Fin 3 :=
  if i = 0 then (1,2) else if i = 1 then (2,2)
  else if i = 2 then (0,0) else (0,1)

/-- The two midpoint recuts jointly distinguish every collapse face. -/
theorem midpoint_face_injective : Function.Injective midpointFace := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [midpointFace] at h ⊢

/-- A swept short-side projection plus a protected gap yields a
macroscopic excess over the exact exchange length. The geometric
clearance must hold at the attained contact, not merely somewhere. -/
theorem protected_sweep_excess {X : Type*} [TopologicalSpace X]
    {γ : Circle → ℂ} {e : ℝ} {K : Set Band} {S : Set X} {f : X → Band}
    {L : X → ℝ} {D ρ : ℝ}
    (he : 0 < e) (hk : Carrier K)
    (hK : ∀ p ∈ K, chordLength γ p = e)
    (hS : IsConnected S) (hf : ContinuousOn f S)
    (h0 : ∃ u : Circle, (0,u) ∈ f '' S)
    (h1 : ∃ v : Circle, (1,v) ∈ f '' S)
    (hgap : ∀ x ∈ S, chordLength γ (f x) = e →
      ρ^2 ≤ 2*D*(L x - chordLength γ (f x))) :
    ∃ x ∈ S, chordLength γ (f x) = e ∧ ρ^2 ≤ 2*D*(L x-e) := by
  obtain ⟨x,hx,hex⟩ := projected_sweep_attains he hk hK hS hf h0 h1
  exact ⟨x,hx,hex,by simpa only [hex] using hgap x hx hex⟩

end SquarePeg.MarkedKite
