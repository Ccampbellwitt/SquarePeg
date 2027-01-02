import SquarePeg.SquareReplacement
import Mathlib.Topology.Perfect

/-!
# Removing a compact countable exceptional set

The support of the remaining defects is compact and can only shrink.
If every named point can be removed in an arbitrarily small region
without creating a square in a fixed chart, then the countable case
finishes in finitely many steps. No uniform rate of regularization
or separation size is needed.
-/

noncomputable section
namespace SquarePeg.Hollow
open Set

variable {σ : Type*}

/-- A collection of admissible alterations of the trace. The final
hypothesis concerns only squares contained in a single fixed chart. -/
structure Surgery (σ : Type*) where
  trace : σ → Set V
  bad : σ → Set V
  compact : ∀ s, IsCompact (trace s)
  compact_bad : ∀ s, IsCompact (bad s)
  sub : ∀ s, bad s ⊆ trace s
  regular : ∀ s, bad s = ∅ → HasSquare (trace s)
  change : ∀ s, ¬ HasSquare (trace s) → ∀ x ∈ bad s,
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∀ W : Set V, IsOpen W → x ∈ W →
      ∃ t, trace t ⊆ trace s ∪ W ∧ bad t ⊆ bad s ∧ x ∉ bad t ∧ ¬ HasSquare (trace t ∩ U)

namespace Surgery

variable (A : Surgery σ)

/-- If there were no square, a local alteration would preserve
square exclusion everywhere and remove the requested bad point. -/
theorem shrink (s : σ) (h : ¬ HasSquare (A.trace s)) (x : V) :
    ∃ t, ¬ HasSquare (A.trace t) ∧ A.bad t ⊆ A.bad s ∧ x ∉ A.bad t := by
  by_cases hx : x ∈ A.bad s
  · obtain ⟨U,ho,hu,hw⟩ := A.change s h x hx
    by_contra hn
    apply h
    apply replacement (A.compact s) (K := {x}) isCompact_singleton
      (singleton_subset_iff.mpr (A.sub s hx)) (U := fun _ : Unit => U) (fun _ => ho)
      (singleton_subset_iff.mpr (mem_iUnion.mpr ⟨(),hu⟩))
    intro W ow kw
    obtain ⟨t,ht,hs,hx',he⟩ := hw W ow (kw (mem_singleton _))
    exact ⟨_,ht,by_contra (fun hh => hn ⟨t,hh,hs,hx'⟩),fun _ => he⟩
  exact ⟨s,h,Subset.rfl,hx⟩

theorem bad_nonempty (s : σ) (h : ¬ HasSquare (A.trace s)) : (A.bad s).Nonempty :=
  nonempty_iff_ne_empty.mpr (fun he => h (A.regular s he))

/-- Enumerate the original exceptional set. If there is still a
defect after every finite step, nested compactness gives a point
that was never removed despite being named. -/
theorem countable_square (s : σ) (hc : (A.bad s).Countable) : HasSquare (A.trace s) := by
  classical
  by_contra hn
  obtain ⟨f,hf⟩ := hc.exists_eq_range (A.bad_nonempty s hn)
  let T := {t : σ // ¬ HasSquare (A.trace t)}
  have hstep (n : ℕ) (z : T) :
      ∃ z' : T, A.bad z'.val ⊆ A.bad z.val ∧ f n ∉ A.bad z'.val := by
    obtain ⟨t,ht,hs,hx⟩ := A.shrink z.val z.property (f n)
    exact ⟨⟨t,ht⟩,hs,hx⟩
  choose step hsub homit using hstep
  let chain : ℕ → T := Nat.rec ⟨s,hn⟩ step
  let K (n : ℕ) := A.bad (chain n).val
  have hsucc (n : ℕ) : K (n+1) ⊆ K n := hsub n (chain n)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    hsucc (fun n => A.bad_nonempty (chain n).val (chain n).property) (A.compact_bad _)
    (fun n => (A.compact_bad _).isClosed)
  have h₀ : x ∈ A.bad s := mem_iInter.mp hx 0
  rw [hf] at h₀
  obtain ⟨n,rfl⟩ := h₀
  exact homit n (chain n) (mem_iInter.mp hx (n+1))

theorem perfect_obstruction (s : σ) (h : ¬ HasSquare (A.trace s)) :
    ∃ K : Set V, Perfect K ∧ K.Nonempty ∧ K ⊆ A.bad s :=
  exists_perfect_nonempty_of_isClosed_of_not_countable (A.compact_bad s).isClosed
    (fun hc => h (A.countable_square s hc))

end Surgery
end SquarePeg.Hollow
