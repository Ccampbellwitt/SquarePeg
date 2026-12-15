import SquarePeg.ExchangeChord
import SquarePeg.OddLift

/-!
# Simultaneous level contacts on an exchange family

For a continuous scalar test changing sign uniformly between two slices
there is a common parameter where both members of an exchanged pair
are zeros. Applying this to the chord carrier fixes the distance between
the marks independently of the test.
-/

noncomputable section

namespace SquarePeg.Exchange

open AlignedIncidence Set
open scoped ComplexConjugate

variable {T Y : Type*} [TopologicalSpace T] [PreconnectedSpace T]
  [TopologicalSpace Y] [ConnectedSpace Y] [CompactSpace Y]

/-- The symmetric and antisymmetric parts of a real test vanish together.
There is no path hypothesis on the parameter space or on the fiber. -/
theorem paired_zero (s : Y → Y) (hs : Continuous s) (hi : Function.Involutive s)
    {w : T × Y → ℝ} (hw : Continuous w) (a b : T)
    (ha : ∀ y, w (a,y) < 0) (hb : ∀ y, 0 < w (b,y)) :
    ∃ t y, w (t,y) = 0 ∧ w (t,s y) = 0 := by
  by_contra hn
  let v := fun p : T × Y => w (p.1,s p.2)
  have hv : Continuous v := hw.comp (continuous_fst.prodMk (hs.comp continuous_snd))
  let z := fun p : T × Y => (⟨w p + v p, w p - v p⟩ : ℂ)
  have hc : Continuous z := continuous_complex_pair.comp ((hw.add hv).prodMk (hw.sub hv))
  have hz (p : T × Y) : z p ≠ 0 := by
    intro e
    have h : w p + v p = 0 := congrArg Complex.re e
    have k : w p - v p = 0 := congrArg Complex.im e
    apply hn
    exact ⟨p.1,p.2,show w p = 0 by linarith,show v p = 0 by linarith⟩
  have he (p : T × Y) : ‖z p‖ * (bearing (z p) : ℂ).re = w p + v p := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re (radial (z p))
  apply no_odd_homotopy s hs hi _ (continuous_bearing hc hz) _ a b
  · intro y
    exact neg_of_mul_neg_right (by rw [he]; exact add_neg (ha y) (ha (s y))) (norm_nonneg _)
  · intro y
    exact pos_of_mul_pos_right (by rw [he]; exact add_pos (hb y) (hb (s y))) (norm_nonneg _)
  · intro t y
    have eq : z (t,s y) = conj (z (t,y)) := by
      apply Complex.ext <;> simp [z,v,hi y]
      ring
    rw [eq,bearing_conj (hz _)]

/-- Every invariant carrier supplies a pair of marks on one slice. -/
theorem carrier_pair {K : Set Band} (hk : Carrier K) {w : T × Circle → ℝ}
    (hw : Continuous w) (a b : T) {c : ℝ}
    (ha : ∀ x, w (a,x) < c) (hb : ∀ x, c < w (b,x)) :
    ∃ t, ∃ p ∈ K, w (t,endpoint p) = c ∧ w (t,endpoint (flip p)) = c := by
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp hk.2.1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk.1
  let s : K → K := fun p => ⟨flip p,hk.2.2 p p.property⟩
  have hs : Continuous s := (continuous_flip.comp continuous_subtype_val).subtype_mk _
  let v := fun p : T × K => w (p.1,endpoint p.2) - c
  have hv : Continuous v := (hw.comp (continuous_fst.prodMk
      (continuous_endpoint.comp (continuous_subtype_val.comp continuous_snd)))).sub continuous_const
  obtain ⟨t,p,h,g⟩ := paired_zero s hs (fun p => Subtype.ext (flip_flip _)) hv a b
    (fun _ => sub_neg.mpr (ha _)) (fun _ => sub_pos.mpr (hb _))
  exact ⟨t,p,p.property,sub_eq_zero.mp h,sub_eq_zero.mp g⟩

/-- One strictly positive distance works for every continuous sweep on
the fixed embedded circle. Both marks belong to the same level fiber. -/
theorem uniform_pair_distance {γ : Circle → ℂ} (hc : Continuous γ)
    (hin : Function.Injective γ) :
    ∃ e : ℝ, 0 < e ∧ ∀ (w : T × Circle → ℝ), Continuous w → ∀ (a b : T) (c : ℝ),
      (∀ x, w (a,x) < c) → (∀ x, c < w (b,x)) →
      ∃ t x y, w (t,x) = c ∧ w (t,y) = c ∧ dist (γ x) (γ y) = e := by
  obtain ⟨e,he,⟨K,hk,hL⟩,_⟩ := exact_chord_length hc hin
  refine ⟨e,he,?_⟩
  intro w hw a b c ha hb
  obtain ⟨t,p,hp,hx,hy⟩ := carrier_pair hk hw a b ha hb
  exact ⟨t,_,_,hy,hx,hL p hp⟩

end SquarePeg.Exchange
