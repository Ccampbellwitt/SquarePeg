import SquarePeg.Geometry
import Mathlib

/-!
# Hugelmeyer's odd bad-wrapping lemma, as a named hypothesis

Much of the later research (from Round 309 of the archived notes on) uses a lemma of
C. Hugelmeyer, *Inscribed squares and relation avoiding paths*, arXiv:2301.01340, Lemma 1.
It is **not** proved here. It is recorded as a `Prop`, `HugelmeyerOddWrapping`, so a theorem
that relies on it must take it as an explicit hypothesis. Nothing is assumed globally.

## The statement in the paper (checked against arXiv v1)

Let `γ` be a Jordan curve, oriented counterclockwise, and `T` the counterclockwise quarter
turn. Put `S₁(a, b) = a + T(b - a)` and `S₂(a, b) = b + T(b - a)`. Take `f` continuous with
`f < 0` inside `γ`, `f = 0` on `γ` and `f > 0` outside. On the off-diagonal cylinder
`C = {(x, y) ∈ γ × γ : x ≠ y}` put `g(x, y) = (f(S₁(x, y)), f(S₂(x, y)))`. A Jordan curve is
*bad* if it inscribes no square; then `g` avoids `0`. Let `b_γ` be the degree of `g` on
`π₁(C) ≅ ℤ`. **Lemma 1:** for every bad Jordan curve, `b_γ` is odd.

In the parametrization of `Geometry.lean`, with `a = vertex0` and `b = vertex1`,
`S₁(a, b) = vertex3` and `S₂(a, b) = vertex2` (see `hugS1_eq_vertex3`, `hugS2_eq_vertex2`).

## The form recorded here

We record the consequence for the fixed-gap loop `t ↦ (γ t, γ (t + δ))`, `0 < δ < 1`, which
represents a generator of `π₁(C)`: every continuous angle of `G t = g(γ t, γ (t + δ))`
changes by an odd multiple of `2π` over one period.

Two choices go beyond the literal text of the paper:

* **No orientation hypothesis.** The parity of the winding does not depend on the
  orientation of `γ`. If `γ` is clockwise, its reflection `γ' = conj ∘ γ` is counterclockwise
  and `f' = f ∘ conj` has the right signs; a direct computation gives
  `g_{γ'}(conj a, conj b) = swap (g_γ(b, a))`. The coordinate swap has degree `-1` on
  `ℝ² \ {0}`, and the loop `t ↦ (γ (t + δ), γ t)` is the fixed-gap loop for `1 - δ`
  reparametrized, so the two windings are negatives of each other and have the same parity.
  This reduction is our own argument, not a statement in the paper.
* **The interior as data.** The interior `U` is passed in as a bounded open set whose
  frontier is the curve. For a Jordan curve this pins `U` down as the bounded complementary
  component, and it avoids needing the Jordan curve theorem.

The nonvanishing of `G` is proved below (`hugelmeyerLoop_ne_zero`); only the odd winding is
assumed.
-/

namespace SquarePeg

open Set

/-- The counterclockwise quarter turn of `ℝ × ℝ`. -/
def quarterTurn (z : ℝ × ℝ) : ℝ × ℝ := (-z.2, z.1)

/-- Hugelmeyer's `S₁(a, b) = a + T(b - a)`. -/
def hugS1 (a b : ℝ × ℝ) : ℝ × ℝ := a + quarterTurn (b - a)

/-- Hugelmeyer's `S₂(a, b) = b + T(b - a)`. -/
def hugS2 (a b : ℝ × ℝ) : ℝ × ℝ := b + quarterTurn (b - a)

lemma hugS1_eq_vertex3 (a b u v : ℝ) :
    hugS1 (a, b) (a + u, b + v) = ((vertex3 a b u v).x, (vertex3 a b u v).y) := by
  simp only [hugS1, quarterTurn, vertex3, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

lemma hugS2_eq_vertex2 (a b u v : ℝ) :
    hugS2 (a, b) (a + u, b + v) = ((vertex2 a b u v).x, (vertex2 a b u v).y) := by
  simp only [hugS2, quarterTurn, vertex2, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

/-- A Jordan curve: a continuous injective map from the circle `ℝ / ℤ`. -/
def IsJordanLoop (γ : AddCircle (1 : ℝ) → ℝ × ℝ) : Prop :=
  Continuous γ ∧ Function.Injective γ

/-- `γ` inscribes a nondegenerate square: some `a = γ s ≠ b = γ t` with `S₁(a, b)` and
`S₂(a, b)` also on the curve. Then `a, b, S₂(a, b), S₁(a, b)` are the vertices of a square in
counterclockwise order. -/
def InscribesSquareOn (γ : AddCircle (1 : ℝ) → ℝ × ℝ) : Prop :=
  ∃ s t : AddCircle (1 : ℝ), γ s ≠ γ t ∧
    hugS1 (γ s) (γ t) ∈ range γ ∧ hugS2 (γ s) (γ t) ∈ range γ

/-- The fixed-gap Hugelmeyer loop `G t = (f (S₁ (γ t, γ (t + δ))), f (S₂ (γ t, γ (t + δ))))`. -/
def hugelmeyerLoop (γ : AddCircle (1 : ℝ) → ℝ × ℝ) (f : ℝ × ℝ → ℝ) (δ : ℝ) (t : ℝ) :
    ℝ × ℝ :=
  (f (hugS1 (γ t) (γ ((t + δ : ℝ) : AddCircle (1 : ℝ)))),
    f (hugS2 (γ t) (γ ((t + δ : ℝ) : AddCircle (1 : ℝ)))))

/-- **Hugelmeyer's odd bad-wrapping lemma**, fixed-gap form (see the module docstring).
If `γ` inscribes no square, every continuous angle `θ` of the loop `G = hugelmeyerLoop γ f δ`,
meaning `G t = r t · (cos θ t, sin θ t)` with `r t = √(G₁² + G₂²)`, changes by an odd multiple
of `2π` over one period. -/
def HugelmeyerOddWrapping : Prop :=
  ∀ (γ : AddCircle (1 : ℝ) → ℝ × ℝ) (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ : ℝ),
    IsJordanLoop γ → IsOpen U → Bornology.IsBounded U → frontier U = range γ →
    Continuous f → (∀ z ∈ U, f z < 0) → (∀ z ∈ range γ, f z = 0) →
    (∀ z, z ∉ U → z ∉ range γ → 0 < f z) → 0 < δ → δ < 1 →
    ¬ InscribesSquareOn γ →
    ∀ θ : ℝ → ℝ, Continuous θ →
      (∀ t, hugelmeyerLoop γ f δ t =
        (Real.sqrt ((hugelmeyerLoop γ f δ t).1 ^ 2 + (hugelmeyerLoop γ f δ t).2 ^ 2) *
            Real.cos (θ t),
          Real.sqrt ((hugelmeyerLoop γ f δ t).1 ^ 2 + (hugelmeyerLoop γ f δ t).2 ^ 2) *
            Real.sin (θ t))) →
      ∀ t, ∃ k : ℤ, Odd k ∧ θ (t + 1) - θ t = 2 * Real.pi * k

/-- Distinct parameters: `t` and `t + δ` are different points of `ℝ / ℤ` when `0 < δ < 1`. -/
lemma coe_ne_coe_add {t δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    (t : AddCircle (1 : ℝ)) ≠ ((t + δ : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := t)
    ⟨le_refl t, by linarith⟩ ⟨by linarith, by linarith⟩).1 h
  linarith

/-- The part of the lemma that needs no topology: if `γ` inscribes no square then the
fixed-gap loop never vanishes. -/
theorem hugelmeyerLoop_ne_zero {γ : AddCircle (1 : ℝ) → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {δ : ℝ} (hγ : IsJordanLoop γ) (hU : ∀ z ∈ U, f z < 0)
    (hout : ∀ z, z ∉ U → z ∉ range γ → 0 < f z) (h0 : 0 < δ) (h1 : δ < 1)
    (hbad : ¬ InscribesSquareOn γ) (t : ℝ) : hugelmeyerLoop γ f δ t ≠ 0 := by
  intro hG
  have hz1 : f (hugS1 (γ t) (γ ((t + δ : ℝ) : AddCircle (1 : ℝ)))) = 0 :=
    congrArg Prod.fst hG
  have hz2 : f (hugS2 (γ t) (γ ((t + δ : ℝ) : AddCircle (1 : ℝ)))) = 0 :=
    congrArg Prod.snd hG
  have onCurve : ∀ z, f z = 0 → z ∈ range γ := by
    intro z hz
    by_contra hnot
    by_cases hzU : z ∈ U
    · exact (hU z hzU).ne hz
    · exact (hout z hzU hnot).ne' hz
  exact hbad ⟨t, (t + δ : ℝ), fun h => coe_ne_coe_add h0 h1 (hγ.2 h),
    onCurve _ hz1, onCurve _ hz2⟩

end SquarePeg
