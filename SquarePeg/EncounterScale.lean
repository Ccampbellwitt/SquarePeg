import SquarePeg.EncounterAxis

/-! A passage across the full reciprocal scale band on fixed sheets. -/
noncomputable section
namespace SquarePeg.Encounter.Readings
open Real Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X] {t : X → I} {z w : X → ℂ}
    (l : Readings t z w)

def band := disagree l.b (fun x => -l.c x) (fun x => ‖z x‖) (1/2) 1

theorem passage (d : Spans t) :
    Links (fun x : l.band => ‖z x‖ = 1/2) (fun x : l.band => ‖z x‖ = 1) := by
  apply Links.band d l.cb l.cc.neg l.cz.norm (by norm_num)
  · intro x h
    rw [(l.lo x h).2.1,(l.lo x h).2.2]
    norm_num
  · intro x h
    rw [(l.hi x h).2.1,(l.hi x h).2.2]
    norm_num
  · intro x h
    exact l.above x (n := 0) (by simpa using h)
  · intro x h
    exact l.below x (n := 0) (by simpa using h)

theorem off (x : l.band) (n : ℤ) : l.b x ≠ n ∧ l.c x ≠ n :=
  ⟨fun h => not_le.mpr (l.above x h) x.property.1.2,
    fun h => not_le.mpr (l.below x h) x.property.1.1⟩

theorem sign (x : l.band) : 0 < l.b x * l.c x := by
  have h := l.off x 0
  rw [Int.cast_zero] at h
  exact lt_of_le_of_ne (by linarith [show l.b x * -l.c x ≤ 0 from x.property.2])
    (mul_ne_zero h.1 h.2).symm

theorem proper (x : l.band) : 0 < t x ∧ t x < 1 := by
  have s := l.sign x
  constructor
  · refine lt_of_le_of_ne bot_le fun h => ?_
    obtain ⟨_,a,b⟩ := l.lo x h.symm
    rw [a,b] at s
    norm_num at s
  · refine lt_of_le_of_ne le_top fun h => ?_
    obtain ⟨_,a,b⟩ := l.hi x h
    rw [a,b] at s
    norm_num at s

private theorem open_floor {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ}
    (c : Continuous f) (n : ℤ) (ne : ∀ y, f y ≠ n) : IsOpen {y | ⌊f y⌋ = n} := by
  have e : {y | ⌊f y⌋ = n} = f ⁻¹' Ioo (n:ℝ) (n+1) := by
    ext y
    exact Int.floor_eq_iff.trans ⟨fun h => ⟨h.1.lt_of_ne (ne y).symm,h.2⟩,
      fun h => ⟨h.1.le,h.2⟩⟩
  rw [e]
  exact isOpen_Ioo.preimage c

def sheet (x : l.band) := (⌊l.b x⌋,⌊l.c x⌋)

theorem open_sheet (n : ℤ × ℤ) : IsOpen {x | l.sheet x = n} := by
  simp only [sheet,Prod.ext_iff]
  exact (open_floor (l.cb.comp continuous_subtype_val) n.1 (fun y => (l.off y _).1)).inter
    (open_floor (l.cc.comp continuous_subtype_val) n.2 (fun y => (l.off y _).2))

def fiber (n : ℤ × ℤ) := {x : l.band | l.sheet x = n}

theorem fixed (d : Spans t) :
    ∃ n, Links (fun x : l.fiber n => ‖z x.val.val‖ = 1/2)
      (fun x : l.fiber n => ‖z x.val.val‖ = 1) :=
  (l.passage d).label l.sheet l.open_sheet

/-- Even a continuous choice of target ratio depending on the entire
configuration can be matched on the same two sheets. -/
theorem match_target (d : Spans t) :
    ∃ n, ∀ q : ↥(l.fiber n) → ℝ, Continuous q → (∀ x, q x ∈ Icc (1/2:ℝ) 1) →
      ∃ x : l.fiber n, ‖z x.val.val‖ = q x := by
  obtain ⟨n,h⟩ := l.fixed d
  refine ⟨n,fun q cq hq => ?_⟩
  have c : Continuous (fun x : l.fiber n => ‖z x.val.val‖) :=
    l.cz.norm.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨x,hx⟩ := h.intermediate (c.sub cq) (t := 0)
    (fun x h => sub_nonpos.mpr (h.trans_le (hq x).1))
    (fun x h => sub_nonneg.mpr ((hq x).2.trans h.ge))
  exact ⟨x,sub_eq_zero.mp hx⟩

end SquarePeg.Encounter.Readings
