import SquarePeg.FilteredBarcode

namespace SquarePeg

/-! Scalar and rank-counting consequences of the four-end window argument.
The rank identity, chain symmetry and strip realization are explicit
hypotheses, not constructions of a Floer complex. -/

/-- A finite interval contributing through its birth must exceed the shift. -/
theorem four_end_birth_long (a b d x y : ℝ)
    (hx : x ≤ b) (hy : b+d < y) : d < y-x := by linarith

/-- A finite interval contributing through its death must exceed the shift. -/
theorem four_end_death_long (a d x y : ℝ)
    (hx : x ≤ a-d) (hy : a < y) : d < y-x := by linarith

/-- Pairwise symmetry of ranks forces even total rank. -/
theorem four_end_even_rank (r₀ r₁ r₂ r₃ : ℕ)
    (h₀ : r₀ = r₂) (h₁ : r₁ = r₃) :
    (r₀+r₁+r₂+r₃) % 2 = 0 := by omega

/-- A cyclic duality of rank maps forces divisibility by four. -/
theorem four_end_cyclic_rank (r₀ r₁ r₂ r₃ : ℕ)
    (h₀ : r₀ = r₁) (h₁ : r₁ = r₂) (h₂ : r₂ = r₃) :
    (r₀+r₁+r₂+r₃) % 4 = 0 := by omega

/-- Rank of a window map after short finite bars have been excluded. -/
noncomputable def fourEndEssentialCount (a b l₁ l₂ : ℝ) : ℕ :=
  (if a < l₁ ∧ l₁ ≤ b then 1 else 0) +
  (if a < l₂ ∧ l₂ ≤ b then 1 else 0)

/-- The rank-window obstruction, with all persistence and symmetry
inputs stated explicitly. The rank function denotes the homology rank
of the inclusion-quotient map with windows (a-d,b] and (a,b+d]. -/
theorem four_end_depth_lower (E beta m l₁ l₂ : ℝ)
    (rank : ℝ → ℝ → ℝ → ℕ) (regular : ℝ → ℝ → ℝ → Prop)
    (hregular : ∀ c d T : ℝ, 0 < T →
      ∃ t : ℝ, 0 < t ∧ t < T ∧ regular (c-t) (c+t) d)
    (hE : 0 < E) (hb : 0 ≤ beta)
    (horder : l₁ ≤ l₂) (hreflect : l₁+l₂ = 2*m)
    (hcount : ∀ a b d : ℝ, regular a b d → a < b → beta < d →
      b-a+2*d < E → rank a b d = fourEndEssentialCount a b l₁ l₂)
    (heven : ∀ a b d : ℝ, regular a b d → a < b → 0 < d →
      b-a+2*d < E → rank a b d % 2 = 0)
    (hfour : ∀ a b d : ℝ, regular a b d → a < b → 0 < d →
      a+b = 2*m → b-a+2*d < E → rank a b d % 4 = 0) :
    E/2 ≤ beta := by
  by_contra hn
  have hsmall : beta < E/2 := lt_of_not_ge hn
  let d : ℝ := (beta+E/2)/2
  have hd : beta < d := by dsimp [d]; linarith
  have hdp : 0 < d := lt_of_le_of_lt hb hd
  have hroom : 0 < E-2*d := by dsimp [d]; linarith
  by_cases heq : l₁ = l₂
  · have hm₁ : l₁ = m := by linarith
    have hm₂ : l₂ = m := by linarith
    obtain ⟨t, ht, htmax, hreg⟩ := hregular m d ((E-2*d)/4) (by linarith)
    have hw : (m+t)-(m-t)+2*d < E := by linarith
    have hab : m-t < m+t := by linarith
    have hsym : (m-t)+(m+t) = 2*m := by ring
    have hc := hcount (m-t) (m+t) d hreg hab hd hw
    have h4 := hfour (m-t) (m+t) d hreg hab hdp hsym hw
    have hleft : m-t < m := by linarith
    have hright : m ≤ m+t := by linarith
    simp [fourEndEssentialCount, hm₁, hm₂, hleft, hright] at hc
    omega
  · have hgap : l₁ < l₂ := lt_of_le_of_ne horder heq
    have hT : 0 < min ((E-2*d)/4) ((l₂-l₁)/2) :=
      lt_min_iff.mpr ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, htmax, hreg⟩ := hregular l₁ d _ hT
    have ht₁ : t ≤ (E-2*d)/4 := le_trans htmax.le (min_le_left _ _)
    have ht₂ : t ≤ (l₂-l₁)/2 := le_trans htmax.le (min_le_right _ _)
    have hab : l₁-t < l₁+t := by linarith
    have hw : (l₁+t)-(l₁-t)+2*d < E := by linarith
    have hc := hcount (l₁-t) (l₁+t) d hreg hab hd hw
    have h2 := heven (l₁-t) (l₁+t) d hreg hab hdp hw
    have hleft : l₁-t < l₁ := by linarith
    have hright : l₁ ≤ l₁+t := by linarith
    have hout : ¬ l₂ ≤ l₁+t := by linarith
    simp [fourEndEssentialCount, hleft, hright, hout] at hc
    omega

/-- An upper bound tending below half the barrier contradicts the lower bound. -/
theorem four_end_depth_squeeze (E beta upper : ℝ)
    (hl : E/2 ≤ beta) (hu : beta ≤ upper) (hs : upper < E/2) :
    False := by linarith

/-- No cross-label term can appear within a window shorter than the barrier. -/
theorem four_end_window_exclusion (a b E x y : ℝ)
    (hx : x ≤ b) (hy : a < y) (hw : b-a < E) :
    ¬ E ≤ x-y := by linarith

/-- Scalar Stokes estimate: a unit detector forces a positive energy. -/
theorem four_end_detector_energy (M energy : ℝ)
    (hM : 0 < M) (h : 1 ≤ M*energy) : 1/M ≤ energy := by
  apply (div_le_iff₀ hM).2
  simpa [mul_comm] using h

end SquarePeg
