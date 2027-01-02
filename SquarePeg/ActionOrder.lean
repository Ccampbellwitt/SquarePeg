import SquarePeg.ActionBand
import Mathlib.Data.Real.Archimedean

/-!
# A critical level varying with the Hamiltonian

Use the same detecting predicate at one fixed parameter and level.
The transfer allowance is signed. For two Hamiltonians it can be
the supremum of the first minus the second. This retains order in
addition to giving the usual Lipschitz estimate.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set
universe u v

structure Sweep (I : Type v) where
  sys : I → Tower.{u}
  cost : I → I → ℝ
  diag : ∀ i, cost i i = 0
  tri : ∀ i j k, cost i k ≤ cost i j + cost j k
  move {i j : I} {a b : ℝ} : b + cost i j ≤ a → (sys i).atLevel a → (sys j).atLevel b
  chain {i j k : I} {a b c : ℝ}
      (p : b + cost i j ≤ a) (q : c + cost j k ≤ b)
      (r : c + cost i k ≤ a) (x : (sys i).atLevel a) :
    move q (move p x) = move r x
  same {i : I} {a b : ℝ} (p : b + cost i i ≤ a) (q : b ≤ a)
      (x : (sys i).atLevel a) : move p x = (sys i).down q x

variable {I : Type v} {F : Sweep.{u} I}

/-- A class remains detectable for a positive margin above the starting
level. No class from the high level has a detectable image. -/
structure Detector (F : Sweep I) where
  center : I
  start : ℝ
  width : ℝ
  top : ℝ
  pos : 0 < width
  room : start + width ≤ top
  near : ∀ i, F.cost center i ≤ width / 4
  back : ∀ i, F.cost i center ≤ width / 4
  sees : (F.sys center).atLevel start → Prop
  survives : ∃ y : (F.sys center).atLevel (start + width),
    sees ((F.sys center).down (show start ≤ start + width by linarith) y)
  vanishes : ∀ y : (F.sys center).atLevel top,
    ¬sees ((F.sys center).down (show start ≤ top by linarith) y)

namespace Detector
variable (D : Detector F) (i j : I) {s : ℝ}

def active (i : I) : Set ℝ :=
  {s | ∃ h : D.start + F.cost i D.center ≤ s, ∃ x : (F.sys i).atLevel s,
    D.sees (F.move h x)}

def level (i : I) : ℝ := sSup (D.active i)

theorem give : D.start + D.width - F.cost D.center i ∈ D.active i := by
  obtain ⟨y,hy⟩ := D.survives
  have f : D.start + D.width - F.cost D.center i + F.cost D.center i ≤
      D.start + D.width := by linarith
  have b : D.start + F.cost i D.center ≤ D.start + D.width - F.cost D.center i :=
    by linarith [D.near i,D.back i,D.pos]
  have r : D.start + F.cost D.center D.center ≤ D.start + D.width :=
    by rw [F.diag]; linarith [D.pos]
  refine ⟨b,F.move f y,?_⟩
  rw [F.chain f b r,F.same r (show D.start ≤ D.start + D.width by linarith [D.pos])]
  exact hy

theorem cap (hs : s ∈ D.active i) : s < D.top + F.cost i D.center := by
  by_contra! ht
  obtain ⟨h,x,k⟩ := hs
  have low : D.start ≤ D.top := by linarith [D.pos,D.room]
  have p : D.start + F.cost D.center D.center ≤ D.top := by simpa [F.diag]
  apply D.vanishes (F.move ht x)
  rw [← F.same p low,F.chain ht p h]
  exact k

theorem exists_active : (D.active i).Nonempty := ⟨_,D.give i⟩

theorem bound : BddAbove (D.active i) :=
  ⟨D.top + F.cost i D.center,fun _ hs => (D.cap i hs).le⟩

theorem lower : D.start + D.width - F.cost D.center i ≤ D.level i :=
  le_csSup (D.bound i) (D.give i)

theorem upper : D.level i ≤ D.top + F.cost i D.center :=
  csSup_le (D.exists_active i) (fun _ hs => (D.cap i hs).le)

theorem order : D.level i ≤ D.level j + F.cost i j := by
  apply csSup_le (D.exists_active i)
  intro a ha
  by_cases h : D.start + F.cost j D.center ≤ a - F.cost i j
  · have p : a - F.cost i j + F.cost i j ≤ a := by linarith
    obtain ⟨q,x,k⟩ := ha
    have t : a - F.cost i j ∈ D.active j := by
      refine ⟨h, F.move p x,?_⟩
      rw [F.chain p h q]
      exact k
    exact (sub_le_iff_le_add).mp (le_csSup (D.bound j) t)
  · linarith [D.near j,D.back j,D.lower j,D.pos]

theorem strict {d : ℝ} (h : F.cost i j ≤ -d) :
    D.level i + d ≤ D.level j := by linarith [D.order i j,h]

theorem stable {d : ℝ} (a : F.cost i j ≤ d) (b : F.cost j i ≤ d) :
    |D.level i - D.level j| ≤ d := by
  rw [abs_le]
  constructor <;> linarith [D.order i j,D.order j i]

end Detector
end SquarePeg.PegScale
