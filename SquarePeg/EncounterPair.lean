import SquarePeg.EncounterSigns

/-! Strict hits inside both complementary actual arcs of the same curve. -/
noncomputable section
namespace SquarePeg.Encounter
open Set Real
open scoped ComplexConjugate unitInterval

/-- A single positive traversal with normalized positions, and a
periodic relative angle lift on that traversal. -/
structure Traversal (γ : ℝ → ℂ) (r c : ℝ) (R : ℂ) (φ : ℝ → ℝ) : Prop where
  atR : γ r = R
  atC : γ c = Complex.I
  rc : r < c
  short : c < r+1
  cont : Continuous φ
  per : φ (r+1) = φ r
  valid : ∀ t, γ t ≠ P ∧ γ t ≠ P*R ∧ Spin (cross P (P*R) (γ t)) (φ t)

def SegmentPair (γ : ℝ → ℂ) (r c : ℝ) (R : ℂ) :=
  ∃ u ∈ Ioo r c, ∃ v ∈ Ioo c (r+1), Inside P (P*R) (γ u) ∧ Inside P (P*R) (γ v)

theorem Readings.contacts {X : Type*} [MetricSpace X] {t : X → I} {z w : X → ℂ}
    (l : Readings t z w) (x : l.band) {γ : ℝ → ℂ} {r c : ℝ} {R : ℂ} {φ : ℝ → ℝ}
    (d : Traversal γ r c R φ) (nr : R ≠ 1) (nc : R ≠ Complex.I)
    (diff : φ r - φ c = l.b x + l.c x) (side : Half R (l.b x)) :
    ∃ n : ℤ, ∃ u ∈ Ioo r c, ∃ v ∈ Ioo c (r+1),
      φ u = 1/2+n ∧ φ v = 1/2+n ∧ Inside P (P*R) (γ u) ∧ Inside P (P*R) (γ v) := by
  have a := (d.valid r).2.2
  have b := (d.valid c).2.2
  rw [d.atR] at a
  rw [d.atC] at b
  obtain ⟨n,h⟩ := l.common_level x nr nc a b diff side
  obtain ⟨u,hu,eu,iu⟩ := strict_hit d.rc.le d.cont.continuousOn
    (fun t _ => d.valid t) rfl rfl h
  obtain ⟨v,hv,ev,iv⟩ := strict_hit d.short.le d.cont.continuousOn
    (fun t _ => d.valid t) rfl d.per h.symm
  exact ⟨n,u,hu,v,hv,eu,ev,iu,iv⟩

end SquarePeg.Encounter
