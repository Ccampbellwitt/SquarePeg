import SquarePeg.MirrorCount
import Mathlib.Data.Int.Interval

/-!
# Two simultaneous collections of actual chords

Each collection is indexed by 2|n|−1 shifts. No chord belongs to
both collections. Endpoints shared across collections are allowed.
-/
noncomputable section
namespace SquarePeg.Mirror
open Set Real Encounter
open scoped ComplexConjugate unitInterval

def labels (n : ℤ) := Finset.Ioo (-|n|) |n|

theorem card_labels (n : ℤ) : (labels n).card = 2 * n.natAbs - 1 := by
  rw [labels,Int.card_Ioo,← Int.natCast_natAbs]
  omega

theorem gap_label {n j : ℤ} (h : j ∈ labels n) :
    j^2 < n^2 ∧ 0 < (n+j)*(2*n-(n+j)) := by
  obtain ⟨p,q⟩ := Finset.mem_Ioo.mp h
  have m := mul_pos (sub_pos.mpr q) (show 0 < |n|+j by omega)
  have a : j^2 < n^2 := by nlinarith [sq_abs n]
  exact ⟨a,by nlinarith⟩

namespace Reading
variable (d : Reading)

theorem inverse_disjoint {x y u v : ℝ} {j k : ℤ} (a : d.Inverse j x y)
    (b : d.Inverse k u v) (h : j ≠ k) :
    Disjoint ({d.γ x,d.γ y} : Set ℂ) {d.γ u,d.γ v} := by
  have f {x y : ℝ} (p : d.Opposite x y) : x ∈ Icc d.r (d.r+1) ∧ y ∈ Icc d.r (d.r+1) :=
    ⟨⟨p.1.1.le,p.1.2.le.trans d.data.short.le⟩,⟨d.data.rc.le.trans p.2.1.le,p.2.2.le⟩⟩
  have g {s t : ℝ} (e : d.γ s = d.γ t) : d.position s = d.position t := by
    rw [position,position,e]
  have l : d.γ x ≠ d.γ u := by
    intro e
    have q : d.γ y = d.γ v := d.position_injective (by rw [a.2.1,b.2.1,g e])
    apply h
    apply Int.cast_injective (α := ℝ)
    rw [← a.2.2,← b.2.2,d.same (f a.1).1 (f b.1).1 e,d.same (f a.1).2 (f b.1).2 q]
  apply disjoint_left.mpr
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro z (rfl|rfl) (e|e)
  · exact l e
  · exact d.different ⟨a.1.1,b.1.2⟩ e
  · exact d.different ⟨b.1.1,a.1.2⟩ e.symm
  have q := g e
  rw [a.2.1,b.2.1] at q
  exact l (d.position_injective ((starRingEnd ℂ).injective q))

def Collections (n : ℤ) :=
  ∃ x y u v : ↥(labels n) → ℝ, ∀ j,
    d.Reflected j.val (x j) (y j) ∧ d.Inverse (n+j.val) (u j) (v j)

theorem collections {n : ℤ} (w : d.φ d.r - d.φ d.c = n) :
    d.Collections n := by
  choose x y hx using fun j : ↥(labels n) => d.reflected w j.val (gap_label j.property).1
  choose u v hu using fun j : ↥(labels n) => d.inverse w (n+j.val) (gap_label j.property).2
  exact ⟨x,y,u,v,fun j => ⟨hx j,hu j⟩⟩

end Reading
end SquarePeg.Mirror
