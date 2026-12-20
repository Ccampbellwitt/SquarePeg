import SquarePeg.MirrorArcs

/-!
# Returning horizontal glides to the physical plane

A solution at every shift gives a pair on opposite open arcs. The
real angle difference records the shift with no modular ambiguity.
-/
noncomputable section
namespace SquarePeg.Mirror.Reading
open Set Real Encounter
open scoped ComplexConjugate unitInterval

variable (d : Reading)

def Opposite (x y : ℝ) := x ∈ Ioo d.r d.c ∧ y ∈ Ioo d.c (d.r+1)

def Reflected (j : ℤ) (x y : ℝ) :=
  d.Opposite x y ∧ d.γ y = swap d.R (d.γ x) ∧ d.φ y - d.φ x = j

theorem different {x y : ℝ} (a : d.Opposite x y) : d.γ x ≠ d.γ y :=
  d.inj x y (a.1.2.trans a.2.1) (by linarith [a.1.1,a.2.2])

theorem actual {f : ℂ → ℂ} (m : d.loop.Meets f) :
    ∃ x y, d.Opposite x y ∧ d.L y = f (d.L x) := by
  obtain ⟨s,a,t,b,k⟩ := m
  exact ⟨_,_,⟨seg_strict d.data.rc b,seg_strict d.data.short a⟩,k⟩

theorem recover {x y : ℝ} {j : ℤ} (o : d.Opposite x y) (h : d.L y = glide j (d.L x)) :
    d.Reflected j x y := by
  have u := congrArg Complex.re h
  have v := congrArg Complex.im h
  simp [L,glide] at u v
  have e : d.φ y - j = d.φ x := by linarith
  have p := ((d.data.valid y).2.2).shift j
  rw [e] at p
  refine ⟨o,reconstruct d.ne (d.off y) (swap_off d.unit (d.off x)) p ?_ ?_,by linarith⟩
  · rw [swap_cross d.unit]
    exact (d.data.valid x).2.2
  rw [swap_height d.unit]
  exact v

theorem reflected {n : ℤ} (w : d.φ d.r - d.φ d.c = n) (j : ℤ) (m : j^2 < n^2) :
    ∃ x y, d.Reflected j x y := by
  obtain ⟨x,y,o,e⟩ := d.actual ((d.sheets w).horizontal j m d.separated)
  exact ⟨x,y,d.recover o e⟩

theorem disjoint {x y u v : ℝ} {j k : ℤ} (a : d.Reflected j x y)
    (b : d.Reflected k u v) (h : j ≠ k) :
    Disjoint ({d.γ x,d.γ y} : Set ℂ) {d.γ u,d.γ v} := by
  have f {x y : ℝ} (p : d.Opposite x y) : x ∈ Icc d.r (d.r+1) ∧ y ∈ Icc d.r (d.r+1) :=
    ⟨⟨p.1.1.le,p.1.2.le.trans d.data.short.le⟩,⟨d.data.rc.le.trans p.2.1.le,p.2.2.le⟩⟩
  have l : d.γ x ≠ d.γ u := by
    intro e
    have q : d.γ y = d.γ v := by rw [a.2.1,b.2.1,e]
    apply h
    apply Int.cast_injective (α := ℝ)
    rw [← a.2.2,← b.2.2,d.same (f a.1).1 (f b.1).1 e,d.same (f a.1).2 (f b.1).2 q]
  apply disjoint_left.mpr
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro z (rfl|rfl) (e|e)
  · exact l e
  · exact d.different ⟨a.1.1,b.1.2⟩ e
  · exact d.different ⟨b.1.1,a.1.2⟩ e.symm
  rw [a.2.1,b.2.1] at e
  have q := congrArg (swap d.R) e
  rw [swap_twice d.unit,swap_twice d.unit] at q
  exact l q

end SquarePeg.Mirror.Reading
