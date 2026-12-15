import SquarePeg.RootProjection
import SquarePeg.CornerExchange

/-! Interpolate two ordered diagonals in a common lifted parameter chart.
A sign change for one completion yields a connected family on which
the other completion has uniform clearance on one side. -/

noncomputable section
namespace SquarePeg.Exchange
open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]

/-- Interpolate a lifted parameter without reducing modulo one. -/
def diagMix (u v : ℝ) (t : I) : ℝ := (1 - t.val) * u + t.val * v

theorem diagMix_gap (a b c d : ℝ) (t : I) :
    diagMix b d t - diagMix a c t = diagMix (b-a) (d-c) t := by
  unfold diagMix
  ring

theorem diagMix_lt {a b c d : ℝ} (hab : a < b) (hcd : c < d) (t : I) :
    diagMix a c t < diagMix b d t := by
  apply sub_pos.mp
  rw [diagMix_gap]
  unfold diagMix
  rcases (unitInterval.nonneg t).eq_or_lt with h | h
  · rw [← h]
    simpa using sub_pos.mpr hab
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) (sub_pos.mpr hab).le)
      (mul_pos h (sub_pos.mpr hcd))

/-- Interpolate the two endpoint parameters at the same fraction. -/
def diagEval (γ : ℝ → ℂ) (ρ : ℂ → ℝ) (z : ℂ)
    (b₀ c₀ b₁ c₁ : X → ℝ) (p : X × I) : ℝ :=
  let B := γ (diagMix (b₀ p.1) (b₁ p.1) p.2)
  let C := γ (diagMix (c₀ p.1) (c₁ p.1) p.2)
  ρ (B + z * (C - B))

omit [CompactSpace X] [ConnectedSpace X] in
private theorem uniform_sign {S : Set (X × I)} (hc : IsCompact S) (hs : IsConnected S)
    {G : X × I → ℝ} (hg : Continuous G) (hn : ∀ p ∈ S, G p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ((∀ p ∈ S, ε ≤ G p) ∨ (∀ p ∈ S, G p ≤ -ε)) := by
  obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn hs.nonempty hg.continuousOn
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn hs.nonempty hg.continuousOn
  rcases lt_or_ge 0 (G u) with h | h
  · exact ⟨G u,h,Or.inl (fun _ hp => hmin hp)⟩
  rcases lt_or_ge (G v) 0 with k | k
  · exact ⟨-G v,neg_pos.mpr k,Or.inr (fun p hp => by rw [neg_neg]; exact hmax hp)⟩
  obtain ⟨p,hp,he⟩ := hs.isPreconnected.intermediate_value hu hv hg.continuousOn
    (show (0 : ℝ) ∈ Icc (G u) (G v) from ⟨h,k⟩)
  exact (hn p hp he).elim

/-- The acute vertices B and C determine the right vertex A and
the genuine missing point Q. Here C = A + J(B-A). -/
theorem diagonal_labels {J A B C : ℂ} (hj : J ^ 2 = -1) (hc : C = A + J * (B-A)) :
    B + ((1+J)/2) * (C-B) = A ∧ B + ((1-J)/2) * (C-B) = B+C-A := by
  rw [hc]
  constructor
  · linear_combination ((B-A) / 2) * hj
  · linear_combination ((A-B) / 2) * hj

/-- The endpoint hypotheses only concern the first completion. In particular
the other completion may vanish on both original diagonals.
Use J = i for the order ABC and J = -i after reversing both acute
endpoints. The interpolation argument itself works for every J. -/
theorem diagonal_interpolation (γ : ℝ → ℂ) (ρ : ℂ → ℝ) (J : ℂ)
    (hγ : Continuous γ) (hρ : Continuous ρ) (b₀ c₀ b₁ c₁ : X → ℝ)
    (hb₀ : Continuous b₀) (hc₀ : Continuous c₀)
    (hb₁ : Continuous b₁) (hc₁ : Continuous c₁)
    (ho₀ : ∀ x, b₀ x < c₀ x) (ho₁ : ∀ x, b₁ x < c₁ x)
    (h₀ : ∀ x, 0 < ρ (γ (b₀ x) + ((1 - J) / 2) * (γ (c₀ x) - γ (b₀ x))))
    (h₁ : ∀ x, ρ (γ (b₁ x) + ((1 - J) / 2) * (γ (c₁ x) - γ (b₁ x))) < 0)
    (hne : ∀ p, diagEval γ ρ ((1 - J) / 2) b₀ c₀ b₁ c₁ p = 0 →
      diagEval γ ρ ((1 + J) / 2) b₀ c₀ b₁ c₁ p ≠ 0) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (∀ x : X, ∃ t : I, (x,t) ∈ S) ∧
      (∀ p ∈ S, 0 < p.2 ∧ p.2 < 1 ∧
        diagMix (b₀ p.1) (b₁ p.1) p.2 < diagMix (c₀ p.1) (c₁ p.1) p.2 ∧
        diagEval γ ρ ((1 - J) / 2) b₀ c₀ b₁ c₁ p = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧
        ((∀ p ∈ S, ε ≤ diagEval γ ρ ((1 + J) / 2) b₀ c₀ b₁ c₁ p) ∨
         (∀ p ∈ S, diagEval γ ρ ((1 + J) / 2) b₀ c₀ b₁ c₁ p ≤ -ε)) := by
  let H := diagEval γ ρ ((1 - J) / 2) b₀ c₀ b₁ c₁
  have cont (z : ℂ) : Continuous (diagEval γ ρ z b₀ c₀ b₁ c₁) := by
    unfold diagEval diagMix
    fun_prop
  have hpos (x : X) : 0 < H (x,0) := by simpa [H,diagEval,diagMix] using h₀ x
  have hneg (x : X) : H (x,1) < 0 := by simpa [H,diagEval,diagMix] using h₁ x
  obtain ⟨S,hc,hs,hr,hproj⟩ := root_projection (fun p => -H p) (cont _).neg
    (fun x => neg_nonpos.mpr (hpos x).le) (fun x => neg_nonneg.mpr (hneg x).le)
  have hz (p) (hp : p ∈ S) : H p = 0 := neg_eq_zero.mp (hr p hp)
  refine ⟨S,hc,hs,hproj,?_,uniform_sign hc hs (cont _) (fun p hp => hne p (hz p hp))⟩
  rintro ⟨x,t⟩ hp
  refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_,unitInterval.lt_one_iff_ne_one.mpr ?_,
    diagMix_lt (ho₀ x) (ho₁ x) t,hz _ hp⟩
  · rintro rfl
    exact (hpos x).ne (hz _ hp).symm
  · rintro rfl
    exact (hneg x).ne (hz _ hp)

end SquarePeg.Exchange
