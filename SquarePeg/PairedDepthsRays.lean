import SquarePeg.ArcReturnEqualInside
import SquarePeg.ArcReturnFront
import SquarePeg.StripCrossing

/-! # Supporting directions and corrected residual tests -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence
open scoped ComplexConjugate

structure Setting (γ : Circle → ℂ) (ρ : ℂ → ℝ) (O : ℂ) : Prop where
  cont : Continuous γ
  inj : Function.Injective γ
  sign : Continuous ρ
  bd : ∀ X, ρ X = 0 ↔ X ∈ range γ
  positive : Positive γ ρ
  inside : 0 < ρ O
  miss : ¬ Exchange.HasCenteredSquare (range γ)
  wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))

def depth (d : Circle) (E Z : ℂ) : ℝ := (conj (d : ℂ) * (E-Z)).re

def height (d : Circle) (O Z : ℂ) : ℝ := (conj (d : ℂ) * (Z-O)).im

structure Ray (γ : Circle → ℂ) (O : ℂ) (d e : Circle) : Prop where
  points : bearing (γ e-O) = d
  unique : ∀ z, bearing (γ z-O) = d → z = e
  support : ∀ z, 0 ≤ depth d (γ e) (γ z)

def Covers (D : Finset Circle) : Prop :=
  ∀ a b : Circle, (b : ℂ) = -(a : ℂ) → a ∉ D → b ∉ D →
    ∃ d ∈ D, 0 < (conj (d : ℂ) * (a : ℂ)).im

def offDiag := {p : PairSpace | p.1 ≠ p.2}

def angle (γ : Circle → ℂ) (O : ℂ) (p : ℝ × Circle) := turn γ p.2 O p.1

def Hit (γ : Circle → ℂ) (ρ : ℂ → ℝ) (q : PairSpace → ℝ) (z : PairSpace) :=
  phase γ ρ z * Circle.exp (q z) = positiveRay 1

structure Strip (γ : Circle → ℂ) (O : ℂ) (ε : ℝ) (C : Set (ℝ × Circle)) : Prop where
  compact : IsCompact C
  connected : IsConnected C
  gaps : ∀ p ∈ C, p.1 ∈ Ioo (0 : ℝ) 1
  turns : ∀ p ∈ C, angle γ O p ∈ Icc π (2*π-ε)
  base : ∃ p ∈ C, angle γ O p = π
  last : ∃ p ∈ C, angle γ O p = 2*π-ε

end SquarePeg.ArcReturn.PairedDepths.Localization
end
