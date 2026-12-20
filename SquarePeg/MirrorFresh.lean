import SquarePeg.MirrorAlternating

/-!
# Location in the original interlacing

Each reflected pair is disjoint from all five data vertices.
The exterior circle hits, too, are fresh by their radius.
-/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

def Fresh (R Z : ℂ) :=
  Z ≠ 0 ∧ Z ≠ 1 ∧ Z ≠ R ∧ Z ≠ Complex.I ∧ Z ≠ Complex.I*R

theorem Fresh.star {R Z : ℂ} (h : Fresh R Z) (u : ‖R‖ = 1) : Fresh R (swap R Z) := by
  have g {a : ℂ} (e : swap R Z = a) : Z = swap R a := by
    rw [← e, swap_twice u]
  refine ⟨fun e => h.1 ?_,fun e => h.2.2.2.2 ?_,fun e => h.2.2.2.1 ?_,
    fun e => h.2.2.1 ?_,fun e => h.2.1 ?_⟩
  · simpa [swap] using g e
  · simpa [swap] using g e
  · exact (g e).trans ((congrArg (swap R) (swap_C R).symm).trans (swap_twice u _))
  · exact (g e).trans (swap_C R)
  exact (g e).trans (by
    rw [show Complex.I*R = swap R 1 by simp [swap],swap_twice u])

theorem fresh_of_large {R Z : ℂ} (u : ‖R‖ = 1) (q : 2 < ‖Z‖ ^ 2) : Fresh R Z := by
  unfold Fresh
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> rw [h] at q <;> norm_num [norm_mul,u] at q

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} {F : Frame Γ K}
    {H : Set (ℝ × ℝ)}

theorem fresh_between (p : ↥F.live × I) (h : F.Interlaced p)
    {t : ℝ} (m : t ∈ Ioo (F.mark p) (F.c p.1)) : Fresh (F.R p) (F.shape p t) := by
  obtain ⟨a,b,s,hs,k⟩ := h
  have d := p.1.property.1
  have i := a.trans m.1
  have l := m.2.trans hs.1
  have r := l.trans hs.2
  have e {u} (z : u ∈ Icc (F.b p.1) (F.d p.1)) (v : t ≠ u) :
      F.shape p t ≠ F.shape p u := fun g => v (F.shape_inj p ⟨i.le,r.le⟩ z g)
  exact ⟨(F.D p) ▸ e (right_mem_Icc.mpr d.le) r.ne,
    (F.B p) ▸ e (left_mem_Icc.mpr d.le) i.ne',
    e ⟨a.le, (b.trans (hs.1.trans hs.2)).le⟩ m.1.ne',
    (F.C p) ▸ e ⟨F.bc _, F.last _⟩ m.2.ne,
    (F.S k) ▸ e ⟨(i.trans l).le,hs.2.le⟩ l.ne⟩

theorem reflected_fresh (d : F.Calibrated H) (s : Second Γ H)
    {x : d.readings.band} {q r : ℝ} {j : ℤ}
    (u : F.relative x.val.val = 1) (h : (reading d x u).Reflected j q r) :
    Fresh (F.R x.val) (F.shape x.val q) ∧ Fresh (F.R x.val) (F.shape x.val r) := by
  have w := fresh_between _ (d.actual s x) h.1.1
  refine ⟨w,?_⟩
  change Fresh _ ((reading d x u).γ r)
  rw [h.2.1]
  exact w.star (reading d x u).unit

end SquarePeg.Mirror
